# Lane 39 · Locked target · 15 December 2026

Yuhan Ye, Saurabh Amin and Asuman Özdağlar, [*Learning Decision-Sufficient Representations for Linear Optimization*](https://proceedings.mlr.press/v336/ye26a.html), Proceedings of Thirty Ninth Conference on Learning Theory (COLT 2026), PMLR **336**, 6924–6975, entry `pmlr-v336-ye26a`. Section 7, “Concluding Remarks and Open Problems,” [proceedings PDF p. 12](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=12) (volume p. 6935), last sentence under “Hardness beyond degeneracy and approximability.” Verbatim, joining lines,

> Moreover, it is open whether one can compute a global SDD whose cardinality is within a constant factor of the minimum.

The PDF checked has SHA-256 `2a465c024498b4dd4028257535a5c869e9f6bf1630f216a9567c82654aa67062`. See also [arXiv:2603.18551](https://arxiv.org/abs/2603.18551).

## Scope

The target is the **approximation** question. As in §3 the computational resource is polynomial time on explicit rational LPs and polyhedral priors. In Definition 1 (p. 4), one fixed sufficient decision dataset (SDD) of linear queries must determine the entire argmin set for every cost in the prior. Only its cardinality may be approximated. We will require strictly positive minimum sizes and address even nondegenerate standard-form LPs (Assumption 12, p. 6) with bounded open convex priors given by strict linear inequalities.

## Distinctness and status check

Checked the sprint inventory, the separate exclusion list and the targets of the other visible lanes. No match. The proceedings state exact hardness and leave approximation open. A search by title, “global SDD,” “sufficient decision datasets,” “minimum measurement dimension” and approximability located a [related preprint on network flows](https://github.com/DannyExperiments/minimum-measurement-dimension-flows) addressing the adjacent exact question. Its [claim scope](https://github.com/DannyExperiments/minimum-measurement-dimension-flows/blob/main/CLAIM_SCOPE_AND_LIMITATIONS.md) expressly excludes approximation. I found no resolution of the selected question in the sources searched. This is a literature check, not a guarantee of priority.
