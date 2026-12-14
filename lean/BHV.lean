import Prediction
import Definitions
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- The prediction at the end of the first part of Section 4.2 of
Bugeaud, Haynes and Velani, for each fixed prime, in the nearest-integer
and infinitely-many-positive-denominators convention. -/
theorem bhv (p : ℕ) (hp : p.Prime) :
    dimH {x : ℝ | tau (fun _ => 1) x <
      tau (fun q : ℕ => (padicNorm p (q : ℚ) : ℝ)) x} = 1 := by
  simp only [classical_eq, padic_eq]
  exact prediction hp

#print Direct.tau
#print Direct.nearest
#check Direct.bhv
#print axioms Direct.bhv
end Direct
