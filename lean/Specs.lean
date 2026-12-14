import Mixed
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

def event (F : ℝ → ℝ) (v : ℝ) (q : ℕ) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ a : ℤ, (q:ℝ)^v * |(q:ℝ)*F t - a| ≤ 1}

structure Grid (p : ℕ) (F : ℝ → ℝ) (δ a Q : ℝ) (M : ℕ) : Prop where
  power : ∃ n : ℕ, M = p ^ n
  pos : 0 < M
  small : (M : ℝ) ≤ Q^4
  cover : ∀ t ∈ Icc (0:ℝ) 1, ∃ j : ℕ, j ≤ M ∧
    |F t - (j:ℝ)/M| ≤ 1 / ((M:ℝ)*(M:ℝ)^δ)
  coarse : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    |t-u| ≤ Q^a * (|F t - F u| + 2/(M:ℝ))
  fine : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    |t-u| ≤ Q^a * (M:ℝ)^δ * (|F t - F u| + 2/Q^4)

def Scales (p : ℕ) (F : ℝ → ℝ) (δ a : ℝ) : Prop :=
  ∀ᶠ Q : ℝ in atTop, ∃ M : ℕ, Grid p F δ a Q M

def Cost (p : ℕ) (δ a v : ℝ) (q : ℕ) : ℝ :=
  256 * ((q:ℝ)^(a-v) + (p:ℝ)^(padicValNat p q) * (q:ℝ)^(a+4*δ-1-v))

end Direct
