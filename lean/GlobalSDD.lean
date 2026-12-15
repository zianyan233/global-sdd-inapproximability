module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace GlobalSDD

/-! The cost and decision spaces after eliminating the equality constraints. -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Space (n m : ℕ) := Vec n × Vec m
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n
abbrev Formula (n k : ℕ) := Fin k → Clause n

variable {n m k : ℕ}

def trueAt (x : Fin n → Bool) (l : Lit n) : Prop := x l.1 = l.2

def holds (x : Fin n → Bool) (C : Clause n) : Prop :=
  trueAt x C.1 ∨ trueAt x C.2.1 ∨ trueAt x C.2.2

def Sat (F : Formula n k) : Prop := ∃ x, ∀ r, holds x (F r)

def score (a : Vec n) (l : Lit n) : ℝ := if l.2 then a l.1 else -a l.1

def test (a : Vec n) (C : Clause n) : ℝ :=
  score a C.1 + score a C.2.1 + score a C.2.2

def Prior (F : Formula n k) (c : Space n m) : Prop :=
  (∀ i, |c.1 i| < 1) ∧ (∀ r, -(3/2 : ℝ) < test c.1 (F r)) ∧
    ∀ j, (n : ℝ) - 1/2 < c.2 j ∧ c.2 j < n

def mass (a : Vec n) : ℝ := ∑ i, |a i|

def roundSign (a : Vec n) (i : Fin n) : Bool := decide (0 ≤ a i)

lemma false_score {a : Vec n} (ha : ∀ i, 1/2 < |a i|) (l : Lit n)
    (hl : ¬ trueAt (roundSign a) l) : score a l ≤ -(1/2 : ℝ) := by
  obtain ⟨i, b⟩ := l
  have hi := ha i
  cases b <;> simp [trueAt, roundSign, score] at hl ⊢
  · rw [abs_of_nonneg hl] at hi
    linarith
  · rw [abs_of_neg hl] at hi
    linarith

theorem round_of_large {F : Formula n k} {c : Space n m} (hc : Prior F c)
    (h : (n : ℝ) - 1/2 < mass c.1) : Sat F := by
  have ha : ∀ i, 1/2 < |c.1 i| := by
    intro i
    have hi : 1 - |c.1 i| ≤ ∑ j, (1 - |c.1 j|) :=
      Finset.single_le_sum (f := fun j => 1 - |c.1 j|)
        (fun j _ => sub_nonneg.mpr (hc.1 j).le) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at hi
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
    unfold mass at h
    linarith
  refine ⟨roundSign c.1, fun r => ?_⟩
  by_contra hb
  simp only [holds, not_or] at hb
  have hr := hc.2.1 r
  unfold test at hr
  linarith [false_score ha _ hb.1, false_score ha _ hb.2.1, false_score ha _ hb.2.2]

def level (n : ℕ) : ℝ := (n : ℝ) - 1/4

lemma level_bounds (hn : 0 < n) :
    0 < level n ∧ (n : ℝ) - 1/2 < level n ∧ level n < n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  unfold level
  constructor
  · linarith
  constructor <;> linarith

def base (n m : ℕ) : Space n m := (0, fun _ => level n)

theorem base_mem (F : Formula n k) (hn : 0 < n) : Prior F (base n m) := by
  refine ⟨by simp [base], fun r => ?_, fun _ => (level_bounds hn).2⟩
  simp [base, test, score]

def encode (x : Fin n → Bool) (b : ℝ) (i : Fin n) : ℝ := if x i then b else -b

lemma score_encode (x : Fin n → Bool) (b : ℝ) (l : Lit n) :
    score (encode x b) l = if x l.1 = l.2 then b else -b := by
  obtain ⟨i, s⟩ := l
  cases s <;> cases h : x i <;> simp [score, encode, h]

lemma test_encode {x : Fin n → Bool} {C : Clause n} (hx : holds x C)
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) : -(3/2 : ℝ) < test (encode x b) C := by
  have lo (l : Lit n) : -b ≤ score (encode x b) l := by
    rw [score_encode]
    split <;> linarith
  have eq (l : Lit n) (h : trueAt x l) : score (encode x b) l = b := by
    change x l.1 = l.2 at h
    simp [score_encode, h]
  unfold test
  have h₁ := lo C.1
  have h₂ := lo C.2.1
  have h₃ := lo C.2.2
  rcases hx with h | h | h
  · linarith [eq _ h]
  · linarith [eq _ h]
  · linarith [eq _ h]

theorem tie_of_sat {F : Formula n k} (hn : 0 < n) (hs : Sat F) :
    ∃ a : Vec n, Prior F (a, fun _ : Fin m => mass a) := by
  obtain ⟨x, hx⟩ := hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b := level n / (n : ℝ)
  have hb : 0 < b := div_pos (level_bounds hn).1 hn'
  have hb' : b < 1 := (div_lt_one hn').mpr (level_bounds hn).2.2
  have habs (i) : |encode x b i| = b := by
    unfold encode
    split <;> simp [abs_of_pos hb]
  have hm : mass (encode x b) = level n := by
    simp only [mass, habs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold b
    field_simp
  refine ⟨encode x b, fun i => (habs i).trans_lt hb', fun r => test_encode (hx r) hb hb', ?_⟩
  intro j
  simpa only [hm] using (level_bounds hn).2

lemma score_cont (l : Lit n) :
    Continuous (fun c : Space n m => score c.1 l) := by
  unfold score
  cases l.2 <;> simp <;> fun_prop

lemma prior_open (F : Formula n k) : IsOpen {c : Space n m | Prior F c} := by
  simp only [Prior, Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (by fun_prop) continuous_const
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro r
    exact isOpen_lt continuous_const
      (((score_cont (F r).1).add (score_cont (F r).2.1)).add (score_cont (F r).2.2))
  apply isOpen_iInter_of_finite
  intro j
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

lemma perturb {F : Formula n k} {c : Space n m} (hc : Prior F c) (v : Space n m) :
    ∃ t : ℝ, 0 < t ∧ Prior F (c + t • v) := by
  have hcont : Continuous (fun t : ℝ => c + t • v) := by fun_prop
  have hmem : c + (0 : ℝ) • v ∈ {d | Prior F d} := by simpa using hc
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Prior F (c + t • v) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ((prior_open F).mem_nhds hmem)
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and hev).exists

/-! Optimization over the simplex of z and the box of radius 1 + sum z. -/

def Valid (z : Vec m) : Prop := (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1
def width (z : Vec m) : ℝ := 1 + ∑ j, z j
def Feas (p : Space n m) : Prop := Valid p.2 ∧ ∀ i, |p.1 i| ≤ width p.2
def cost (c p : Space n m) : ℝ := (∑ i, c.1 i * p.1 i) + ∑ j, c.2 j * p.2 j
def Opt (c p : Space n m) : Prop := Feas p ∧ ∀ q, Feas q → cost c p ≤ cost c q

def pick (a : Vec n) (z : Vec m) : Space n m :=
  (fun i => if 0 ≤ a i then -width z else width z, z)

def extra (c : Space n m) (z : Vec m) : ℝ := ∑ j, (c.2 j - mass c.1) * z j

lemma valid_zero : Valid (0 : Vec m) := by simp [Valid]

lemma width_pos {z : Vec m} (hz : Valid z) : 0 < width z :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hz.1 j)

lemma pick_feas (a : Vec n) {z : Vec m} (hz : Valid z) : Feas (pick a z) := by
  refine ⟨hz, fun i => ?_⟩
  simp only [pick]
  split <;> simp [abs_of_pos (width_pos hz)]

lemma expand_cost (c : Space n m) (z : Vec m) :
    -mass c.1 + extra c z =
      (∑ i, -( |c.1 i| * width z)) + ∑ j, c.2 j * z j := by
  simp only [extra, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib, ← Finset.sum_mul, width, mass]
  ring

lemma cost_lb (c : Space n m) {p : Space n m} (hp : Feas p) :
    -mass c.1 + extra c p.2 ≤ cost c p := by
  rw [expand_cost, cost]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (hp.2 i) (abs_nonneg (c.1 i))
  rw [← abs_mul] at hi
  exact (abs_le.mp hi).1

lemma cost_pick (c : Space n m) (z : Vec m) :
    cost c (pick c.1 z) = -mass c.1 + extra c z := by
  rw [expand_cost, cost]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pick]
  split
  · rename_i h
    rw [abs_of_nonneg h, mul_neg]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

lemma opt_pick {c : Space n m} (h : ∀ j, mass c.1 ≤ c.2 j)
    {z : Vec m} (hz : Valid z) (he : extra c z = 0) : Opt c (pick c.1 z) := by
  refine ⟨pick_feas _ hz, fun q hq => ?_⟩
  rw [cost_pick, he]
  refine le_trans (add_le_add le_rfl ?_) (cost_lb c hq)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (h j)) (hq.1.1 j)

lemma strict_of_unsat {F : Formula n k} (hu : ¬ Sat F)
    {c : Space n m} (hc : Prior F c) (j : Fin m) : mass c.1 < c.2 j :=
  lt_of_le_of_lt (le_of_not_gt fun h => hu (round_of_large hc h)) (hc.2.2 j).1

theorem opt_of_strict {c p : Space n m} (h : ∀ j, mass c.1 < c.2 j) :
    Opt c p ↔ Feas p ∧ p.2 = 0 ∧ (∑ i, c.1 i * p.1 i) = -mass c.1 := by
  have hnonneg (z : Vec m) (hz : Valid z) (j : Fin m) :
      0 ≤ (c.2 j - mass c.1) * z j :=
    mul_nonneg (sub_nonneg.mpr (h j).le) (hz.1 j)
  have lb (q : Space n m) (hq : Feas q) : -mass c.1 ≤ cost c q :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hnonneg _ hq.1 j))
      (cost_lb c hq)
  constructor
  · intro hp
    have eq : cost c p = -mass c.1 := by
      apply le_antisymm _ (lb p hp.1)
      have b := hp.2 _ (pick_feas c.1 (valid_zero (m := m)))
      rw [cost_pick] at b
      simpa [extra] using b
    have le := cost_lb c hp.1
    rw [eq] at le
    have hz : p.2 = 0 := by
      funext j
      apply le_antisymm _ (hp.1.1.1 j)
      by_contra! hj
      have pos := mul_pos (sub_pos.mpr (h j)) hj
      have single : (c.2 j - mass c.1) * p.2 j ≤ extra c p.2 :=
        Finset.single_le_sum (f := fun i => (c.2 i - mass c.1) * p.2 i)
          (fun i _ => hnonneg _ hp.1.1 i) (Finset.mem_univ j)
      linarith
    exact ⟨hp.1, hz, by simpa [cost, hz] using eq⟩
  · rintro ⟨hp, hz, eq⟩
    refine ⟨hp, fun q hq => ?_⟩
    simpa [cost, hz, eq] using lb q hq

/-! Equal readings must determine the entire set of optimizers.
We allow an arbitrary real linear map, with any finite output index. -/

variable {B : Type}

def Sufficient (F : Formula n k) (L : Space n m →ₗ[ℝ] (B → ℝ)) : Prop :=
  ∀ c d, Prior F c → Prior F d → L c = L d → ∀ p, Opt c p ↔ Opt d p

def Achieves (F : Formula n k) (m r : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (L : Space n m →ₗ[ℝ] (B → ℝ)),
    Fintype.card B = r ∧ Sufficient F L

def Minimum (F : Formula n k) (m r : ℕ) : Prop :=
  Achieves F m r ∧ ∀ s, Achieves F m s → r ≤ s

theorem unsat_upper {F : Formula n k} (hu : ¬ Sat F) : Achieves F m n := by
  refine ⟨Fin n, inferInstance, LinearMap.fst ℝ (Vec n) (Vec m), Fintype.card_fin _, ?_⟩
  intro c d hc hd he p
  change c.1 = d.1 at he
  rw [opt_of_strict (strict_of_unsat hu hc), opt_of_strict (strict_of_unsat hu hd), he]

def readAll (n m : ℕ) : Space n m →ₗ[ℝ] (Fin n ⊕ Fin m → ℝ) where
  toFun c := Sum.elim c.1 c.2
  map_add' _ _ := by ext i; cases i <;> rfl
  map_smul' _ _ := by ext i; cases i <;> rfl

theorem full_upper (F : Formula n k) : Achieves F m (n + m) := by
  refine ⟨Fin n ⊕ Fin m, inferInstance, readAll n m, by simp, ?_⟩
  intro c d _ _ he p
  have : c = d := Prod.ext (funext fun i => congrFun he (.inl i))
    (funext fun j => congrFun he (.inr j))
  rw [this]

lemma equal_at_opt {c p q : Space n m} (hp : Opt c p) (hq : Opt c q) :
    cost c p = cost c q := le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

def unitVec (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

lemma unit_valid (i : Fin n) : Valid (unitVec i) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold unitVec
    split <;> simp
  · simp [unitVec]

lemma base_opt (hn : 0 < n) (x : Vec n) (hx : ∀ i, |x i| ≤ 1) :
    Opt (base n m) (x, 0) := by
  refine ⟨⟨valid_zero, by simpa [width] using hx⟩, fun q hq => ?_⟩
  have h : 0 ≤ ∑ j, level n * q.2 j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (level_bounds hn).1.le (hq.1.1 j))
  simpa [cost, base] using h

variable {F : Formula n k} {L : Space n m →ₗ[ℝ] (B → ℝ)}

lemma keep {v c : Space n m} (hL : Sufficient F L) (hv : L v = 0)
    (hc : Prior F c) : ∃ t : ℝ, 0 < t ∧ ∀ p, Opt c p → Opt (c + t • v) p := by
  obtain ⟨t, ht, hd⟩ := perturb hc v
  exact ⟨t, ht, fun p => (hL c _ hc hd (by simp [hv]) p).mp⟩

theorem kernel_fst (hn : 0 < n) (hL : Sufficient F L) {v : Space n m}
    (hv : L v = 0) : v.1 = 0 := by
  obtain ⟨t, ht, keepOpt⟩ := keep hL hv (base_mem F hn)
  have h0 := keepOpt _ (base_opt hn 0 (by simp))
  funext i
  have hi := keepOpt _ (base_opt hn (unitVec i) (by
    intro j
    unfold unitVec
    split <;> simp))
  have he := equal_at_opt hi h0
  simp [cost, base, unitVec, mul_ite, ht.ne'] at he
  exact he

lemma tie_opt (a : Vec n) {z : Vec m} (hz : Valid z) :
    Opt (a, fun _ => mass a) (pick a z) :=
  opt_pick (fun _ => le_rfl) hz (by simp [extra])

theorem kernel_zero (hn : 0 < n) (hs : Sat F) (hL : Sufficient F L)
    {v : Space n m} (hv : L v = 0) : v = 0 := by
  have hf := kernel_fst hn hL hv
  obtain ⟨a, ha⟩ := tie_of_sat (m := m) hn hs
  obtain ⟨t, ht, keepOpt⟩ := keep hL hv ha
  let d : Space n m := (a, fun _ => mass a) + t • v
  have hd : d.1 = a := by simp [d, hf]
  refine Prod.ext hf ?_
  funext j
  have he : cost d (pick a (unitVec j)) = cost d (pick a 0) :=
    equal_at_opt (keepOpt _ (tie_opt a (unit_valid j))) (keepOpt _ (tie_opt a valid_zero))
  rw [← hd, cost_pick, cost_pick] at he
  simp [extra, unitVec, mul_ite, d, hf, ht.ne'] at he
  exact he

variable [Fintype B]

theorem lower (hn : 0 < n) (hL : Sufficient F L) : n ≤ Fintype.card B := by
  let M := L.comp (LinearMap.inl ℝ (Vec n) (Vec m))
  have hi : Function.Injective M := by
    intro x y h
    have hv : L (x - y, 0) = 0 := by
      change L (x, 0) = L (y, 0) at h
      simpa [M] using (show M (x - y) = 0 by rw [map_sub, show M x = M y from h, sub_self])
    exact sub_eq_zero.mp (kernel_fst hn hL hv)
  simpa [Vec, Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem sat_lower (hn : 0 < n) (hs : Sat F) (hL : Sufficient F L) :
    n + m ≤ Fintype.card B := by
  have hi : Function.Injective L := by
    intro x y h
    exact sub_eq_zero.mp (kernel_zero hn hs hL (v := x - y) (by rw [map_sub, h, sub_self]))
  simpa [Space, Vec, Module.finrank_prod, Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem gap (F : Formula n k) (hn : 0 < n) (m : ℕ) :
    (¬ Sat F → Minimum F m n) ∧ (Sat F → Minimum F m (n + m)) := by
  constructor
  · intro hu
    refine ⟨unsat_upper hu, ?_⟩
    rintro s ⟨B, hB, L, rfl, hL⟩
    exact lower hn hL
  · intro hs
    refine ⟨full_upper F, ?_⟩
    rintro s ⟨B, hB, L, rfl, hL⟩
    exact sat_lower hn hs hL

theorem distinguish (F : Formula n k) (hn : 0 < n) {r K : ℕ}
    (hsize : K * n < n + m) (ha : Achieves F m r)
    (happrox : ∀ s, Achieves F m s → r ≤ K * s) :
    Sat F ↔ K * n < r := by
  constructor
  · intro hs
    exact lt_of_lt_of_le hsize (((gap F hn m).2 hs).2 r ha)
  · intro h
    by_contra hu
    exact h.not_ge (happrox n (unsat_upper hu))


/-! The actual standard-form LP, including all the raw costs. -/

abbrev Raw (n m : ℕ) := (Vec n × Vec n) × (Vec m × ℝ)

/-- In order, the two n-blocks, the simplex coordinates and their slack. -/
def LP (u : Raw n m) : Prop :=
  (∀ i, 0 ≤ u.1.1 i ∧ 0 ≤ u.1.2 i ∧ u.1.1 i + u.1.2 i + u.2.2 = 2) ∧
  (∀ j, 0 ≤ u.2.1 j) ∧ 0 ≤ u.2.2 ∧ u.2.2 + ∑ j, u.2.1 j = 1

def unpack (u : Raw n m) : Space n m := (u.1.1 - u.1.2, u.2.1)

def pack (p : Space n m) : Raw n m :=
  ((fun i => (width p.2 + p.1 i)/2, fun i => (width p.2 - p.1 i)/2),
    p.2, 1 - ∑ j, p.2 j)

lemma unpack_pack (p : Space n m) : unpack (pack p) = p := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [unpack, pack, Pi.sub_apply]
  ring

lemma pack_ok {p : Space n m} (hp : Feas p) : LP (pack p) := by
  refine ⟨fun i => ?_, hp.1.1, sub_nonneg.mpr hp.1.2, sub_add_cancel _ _⟩
  have h := abs_le.mp (hp.2 i)
  simp only [pack, width] at *
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.2]
  · ring

lemma unpack_ok {u : Raw n m} (hu : LP u) : Feas (unpack u) := by
  have hs := hu.2.2.2
  refine ⟨⟨hu.2.1, ?_⟩, fun i => ?_⟩
  · simp only [unpack]
    linarith [hu.2.2.1]
  · simp only [unpack, Pi.sub_apply, width]
    obtain ⟨hp, hq, he⟩ := hu.1 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩

def avg (c : Raw n m) (i : Fin n) : ℝ := (c.1.1 i + c.1.2 i)/2

def effective (n m : ℕ) : Raw n m →ₗ[ℝ] Space n m where
  toFun c := (fun i => (c.1.1 i - c.1.2 i)/2, fun j => c.2.1 j - c.2.2 + ∑ i, avg c i)
  map_add' c d := by
    have e (i) : avg (c + d) i = avg c i + avg d i := by
      simp only [avg, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    ext i <;> simp [e, Finset.sum_add_distrib] <;> ring
  map_smul' t c := by
    have e (i) : avg (t • c) i = t * avg c i := by
      simp [avg]
      ring
    ext i <;> simp [e, ← Finset.mul_sum] <;> ring

def sectionCost (n m : ℕ) : Space n m →ₗ[ℝ] Raw n m where
  toFun c := ((c.1, -c.1), c.2, 0)
  map_add' c d := by ext <;> simp [add_comm]
  map_smul' t c := by ext <;> simp

lemma effective_section (c : Space n m) :
    effective n m (sectionCost n m c) = c := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change (c.1 i - -c.1 i)/2 = c.1 i
    ring
  · simp [sectionCost, effective, avg]

def RawPrior (F : Formula n k) (c : Raw n m) : Prop :=
  Prior F (effective n m c) ∧ (∀ i, |avg c i| < 1) ∧ |c.2.2| < 1

lemma section_mem {c : Space n m} (hc : Prior F c) : RawPrior F (sectionCost n m c) := by
  refine ⟨by rw [effective_section]; exact hc, ?_⟩
  simp [avg, sectionCost]

def lpCost (c u : Raw n m) : ℝ :=
  (∑ i, (c.1.1 i * u.1.1 i + c.1.2 i * u.1.2 i)) +
  (∑ j, c.2.1 j * u.2.1 j) + c.2.2 * u.2.2

lemma cost_identity (c : Raw n m) {u : Raw n m} (hu : LP u) :
    lpCost c u = cost (effective n m c) (unpack u) + ((∑ i, avg c i) + c.2.2) := by
  have e (i) : c.1.1 i * u.1.1 i + c.1.2 i * u.1.2 i =
      (c.1.1 i - c.1.2 i)/2 * (u.1.1 i - u.1.2 i) + avg c i * (2 - u.2.2) := by
    have h : 2 - u.2.2 = u.1.1 i + u.1.2 i := by linarith [(hu.1 i).2.2]
    rw [h, avg]
    ring
  have hs : (∑ j, u.2.1 j) = 1 - u.2.2 := by linarith [hu.2.2.2]
  simp only [lpCost, e, cost, unpack, effective, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hs]
  ring

def LPOpt (c u : Raw n m) : Prop := LP u ∧ ∀ v, LP v → lpCost c u ≤ lpCost c v

theorem transfer (c : Raw n m) {u : Raw n m} (hu : LP u) :
    LPOpt c u ↔ Opt (effective n m c) (unpack u) := by
  constructor
  · intro h
    refine ⟨unpack_ok hu, fun p hp => ?_⟩
    have hh := h.2 _ (pack_ok hp)
    rw [cost_identity c hu, cost_identity c (pack_ok hp), unpack_pack] at hh
    exact le_of_add_le_add_right hh
  · intro h
    refine ⟨hu, fun v hv => ?_⟩
    rw [cost_identity c hu, cost_identity c hv]
    exact add_le_add (h.2 _ (unpack_ok hv)) le_rfl

def RawAchieves (F : Formula n k) (m r : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (L : Raw n m →ₗ[ℝ] (B → ℝ)),
    Fintype.card B = r ∧
      ∀ c d, RawPrior F c → RawPrior F d → L c = L d → ∀ u, LPOpt c u ↔ LPOpt d u

theorem raw_iff (F : Formula n k) (m r : ℕ) : RawAchieves F m r ↔ Achieves F m r := by
  constructor
  · rintro ⟨B, hB, L, hcard, hL⟩
    refine ⟨B, hB, L.comp (sectionCost n m), hcard, ?_⟩
    intro c d hc hd he p
    by_cases hp : Feas p
    · have h := hL _ _ (section_mem hc) (section_mem hd) he (pack p)
      rwa [transfer _ (pack_ok hp), transfer _ (pack_ok hp), effective_section,
        effective_section, unpack_pack] at h
    · simp [Opt, hp]
  · rintro ⟨B, hB, L, hcard, hL⟩
    refine ⟨B, hB, L.comp (effective n m), hcard, ?_⟩
    intro c d hc hd he u
    by_cases hu : LP u
    · rw [transfer _ hu, transfer _ hu]
      exact hL _ _ hc.1 hd.1 he _
    · simp [LPOpt, hu]

def RawMinimum (F : Formula n k) (m r : ℕ) : Prop :=
  RawAchieves F m r ∧ ∀ s, RawAchieves F m s → r ≤ s

theorem raw_gap (F : Formula n k) (hn : 0 < n) (m : ℕ) :
    (¬ Sat F → RawMinimum F m n) ∧ (Sat F → RawMinimum F m (n + m)) := by
  simpa only [RawMinimum, raw_iff, Minimum] using gap F hn m

/-- One call to a K-approximation with m=Kn decides the 3-CNF. -/
theorem raw_distinguish (F : Formula n k) (hn : 0 < n) {r K : ℕ}
    (ha : RawAchieves F (K*n) r)
    (happrox : ∀ s, RawAchieves F (K*n) s → r ≤ K * s) :
    Sat F ↔ K * n < r := by
  exact distinguish F hn (m := K*n) (Nat.lt_add_of_pos_left hn) ((raw_iff _ _ _).mp ha)
    (fun s hs => happrox s ((raw_iff _ _ _).mpr hs))

end GlobalSDD

#print axioms GlobalSDD.round_of_large
#print axioms GlobalSDD.tie_of_sat
#print axioms GlobalSDD.opt_of_strict
#print axioms GlobalSDD.kernel_zero
#print axioms GlobalSDD.gap
#print axioms GlobalSDD.transfer
#print axioms GlobalSDD.raw_iff
#print axioms GlobalSDD.raw_gap
#print axioms GlobalSDD.raw_distinguish
