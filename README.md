# Ordinary and mixed approximation exponents differ on a set of full dimension

**Robin Gounder<sup>1</sup> and Samuel Schmidt<sup>1,2</sup>**  
¹ Vaionex Corporation · ² Cornell University  
Correspondence via [robin@vaionex.com](mailto:robin@vaionex.com)

[Download the paper (PDF, 14 December 2026)](https://github.com/Kohze/bhv-direct/releases/download/v1.0.2/Gounder-Schmidt-2026-Ordinary-and-Mixed-Approximation-Exponents.pdf) | [Source files and checksums, v1.0.2](https://github.com/Kohze/bhv-direct/releases/tag/v1.0.2)

For each fixed prime $p$, the set of real $x$ with $\tau_p(x)>\tau(x)$ has Hausdorff dimension one. This is the prediction in [Bugeaud, Haynes and Velani, Section 4.2](https://arxiv.org/pdf/0909.3923#page=12). Read the [four-page proof](output/pdf/Gounder-Schmidt-2026-Ordinary-and-Mixed-Approximation-Exponents.pdf) and inspect the [final Lean theorem](lean/BHV.lean).

## What the proof establishes

The public theorem `Direct.bhv` assumes only that $p$ is prime. It uses Mathlib's `dimH` and rational $p$-adic norm. The [definitions](lean/Definitions.lean) use nearest-integer distance and an infinite set of **positive** denominators. A [second formulation](tests/Statement.lean) checks that the result agrees with taking the supremum of all admissible real exponents in the signed extended reals, including infinite values. Zero is always admissible.

The proof is direct. It does not import the conditional dimension law, `Construction` or `SmallSavings` from the earlier project. It reuses [ShiftedCore](lean/ShiftedCore.lean) and [Mixed](lean/Mixed.lean) from that project for definitions and elementary lemmas. Every local source needed to check the theorem is included here.

The set may depend on $p$. The proof does not establish one simultaneous set for all primes, the shifted law for convergent denominators, or bad approximability. It does not resolve the general mixed Littlewood conjecture. The [literature note](PRIOR_ART.md) explains why priority remains open and describes a related, unformalized use of existing Fourier estimates.

## Guide to the formal argument

| File | Role |
|---|---|
| [Specs](lean/Specs.lean) | States the two distance estimates and the exceptional-set cost as definitions. |
| [MapBase](lean/MapBase.lean), [Map](lean/Map.lean) | Construct the limit map on increasingly fine prime-power grids. Prove the distance estimates and arbitrarily large prime-power hits. |
| [Count](lean/Count.lean) | Count the possible pairs of rational numerators by their determinant. Use different parameter diameters on the two main terms. |
| [Sum](lean/Sum.lean) | Sum the valuation term by writing a denominator as a prime power times its remaining factor. |
| [Sieve](lean/Sieve.lean) | Apply Borel–Cantelli in parameter space. Convert the forced prime-power hits into a mixed exponent lower bound. |
| [Inverse](lean/Inverse.lean) | Prove the inverse Hölder bound and transfer a dimension lower bound to the image. |
| [Prediction](lean/Prediction.lean) | Prove the quantitative bound and take the supremum over shrinking positive gaps. |
| [Definitions](lean/Definitions.lean), [BHV](lean/BHV.lean) | Match the published formulation and prove the final statement. |

## Reproduce

Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` are pinned. With Elan, Git, and Python 3 installed, run the following from the extracted directory.

```text
cd lean
lake update
lake exe cache get
lake build
python replay.py --fresh
python ../tests/check.py
```

The actual isolated build here used `python replay.py --mathlib PATH_TO_PREBUILT_MATHLIB --fresh`. That option uses the dependency paths of a prebuilt checkout of the pinned revision. The script copies the twelve Lean sources to a fresh temporary directory, prints a digest of every source, treats warnings as errors, checks the final axiom report, and calls `leanchecker -v --fresh BHV` to replay the import closure from an empty environment. See the [build and replay log](verification.txt).

The [additional checks](tests/check.py) compile and replay the signed formulation against the compiled project and require three deliberately mismatched uses of the main theorem to fail. The [control log](tests/controls.txt) records these intentional errors. For an environment where the project and dependencies are already on `LEAN_PATH`, the test script accepts `--on-path`. These controls verify the scope of a proof term, not the impossibility of other proofs.

To rebuild the paper from [LaTeX](direct.tex), run `python build.py direct` at the package root. This uses XeLaTeX, the included style, Times New Roman and the newtx math fonts. The included PDF can be read without those tools.

## Trust and review

The accepted axiom list is `propext`, `Classical.choice`, and `Quot.sound`. The final theorem has no admitted steps or project-specific axioms. The fresh check uses the Lean kernel implementation. It is not a second proof assistant or an independent human referee. The PDF and the literature note are prose. Only the Lean statements are kernel checked.

OpenAI models, including Codex, helped develop the mathematical argument, write and check the Lean formalization, and draft and revise the manuscript. AI-assisted reviews tested individual proof steps. No independent human peer review or scholarly priority is claimed.
