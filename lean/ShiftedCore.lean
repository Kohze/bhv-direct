import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace Shifted

/-- The uniform rational lower bound form of bad approximability. -/
def Bad (x : ℝ) : Prop :=
  x ∈ Ioo (0 : ℝ) 1 ∧ ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → ∀ a : ℤ, c ≤ q * |(q : ℝ) * x - a|

/-- Actual regular continued-fraction data at a nonterminal step. -/
def Convergent (x : ℝ) (q : ℕ) : Prop :=
  ∃ (n a : ℕ), ¬ (GenContFract.of x).TerminatedAt n ∧
    (GenContFract.of x).nums n = (a : ℝ) ∧ (GenContFract.of x).dens n = (q : ℝ)

/-- Existence of a high enough power avoids computing a maximum valuation. -/
def Hit (b : ℕ) (y : ℤ) (δ : ℝ) (q : ℕ) : Prop :=
  ∃ k : ℕ, (↑(b ^ k) : ℤ) ∣ (q : ℤ) - y ∧ (q : ℝ) ^ δ ≤ ↑(b ^ k)

def target (b : ℕ) (y : ℤ) (δ : ℝ) : Set ℝ :=
  {x | Bad x ∧ ∀ L : ℕ, ∃ q : ℕ, L ≤ q ∧ y.natAbs < q ∧ Convergent x q ∧ Hit b y δ q}

def simultaneous (δ : ℝ) : Set ℝ :=
  {x | ∀ b : ℕ, 2 ≤ b → ∀ y : ℤ, x ∈ target b y δ}

theorem convergent_bound {x : ℝ} {q : ℕ} (hq : 0 < q) (h : Convergent x q) :
    ∃ a : ℕ, |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * q) := by
  obtain ⟨n,a,hn,ha,hd⟩ := h
  have he := GenContFract.abs_sub_convs_le hn
  have hm := GenContFract.of_den_mono (v := x) (n := n)
  rw [GenContFract.conv_eq_num_div_den, ha, hd] at he
  rw [hd] at hm
  exact ⟨a, he.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hm (by positivity)))⟩

theorem residual {x : ℝ} {q a : ℕ} (hq : 0 < q)
    (h : |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * q)) :
    (q : ℝ) * |(q : ℝ) * x - a| ≤ 1 := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (q : ℝ)*x - a = q * (x - (a : ℝ)/q) := by field_simp
  rw [e, abs_mul, abs_of_pos hp, ← mul_assoc, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

/-- This larger set uses arbitrary rational approximants. -/
def relaxed (b : ℕ) (y : ℤ) (δ : ℝ) : Set ℝ :=
  {x | x ≤ 1 ∧ ∀ L : ℕ, ∃ q a : ℕ, L ≤ q ∧ 0 < q ∧ Hit b y δ q ∧
    |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * q)}

theorem target_relaxed (b : ℕ) (y : ℤ) (δ : ℝ) :
    target b y δ ⊆ relaxed b y δ := by
  rintro x ⟨hx, h⟩
  refine ⟨hx.1.2.le, fun L => ?_⟩
  obtain ⟨q,hL,hq,hc,hh⟩ := h L
  obtain ⟨a,ha⟩ := convergent_bound (by omega) hc
  exact ⟨q,a,hL,by omega,hh,ha⟩

/-- Powers of the same base are nested, even for composite bases. -/
theorem hit_gap {b u v : ℕ} {y : ℤ} {δ : ℝ} (hd : 0 ≤ δ)
    (hu : Hit b y δ u) (hv : Hit b y δ v) (hlt : u < v) :
    (u : ℝ) ^ δ ≤ (v : ℝ) - u := by
  obtain ⟨i,hi,hu⟩ := hu
  obtain ⟨j,hj,hv⟩ := hv
  have hdiv : (↑(b ^ (min i j)) : ℤ) ∣ (v : ℤ) - u := by
    rw [show (v : ℤ) - u = ((v : ℤ) - y) - (u - y) by ring]
    apply dvd_sub
    · exact dvd_trans (by exact_mod_cast pow_dvd_pow b (min_le_right i j)) hj
    · exact dvd_trans (by exact_mod_cast pow_dvd_pow b (min_le_left i j)) hi
  have hb := Int.le_of_dvd (by omega) hdiv
  refine le_trans (b := (↑(b ^ min i j) : ℝ)) ?_ (by exact_mod_cast hb)
  rcases le_total i j with hij|hji
  · rwa [min_eq_left hij]
  · rw [min_eq_right hji]
    exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) hd).trans hv

#print axioms Shifted.convergent_bound
#print axioms Shifted.hit_gap
end Shifted
