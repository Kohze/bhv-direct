import Specs
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- Convert the scale estimate to a uniform inverse Hölder inequality.
We allow any positive radius above the distance to handle coincidences. -/
theorem inverse_bound {p : ℕ} {F : ℝ → ℝ} {δ a : ℝ} (hd : 0 < δ)
    (hs : 0 < 1-(a+4*δ)) (h : Scales p F δ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      |t-u| ≤ C * |F t-F u| ^ (1-(a+4*δ)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (Filter.Eventually.and h (eventually_ge_atTop (1:ℝ)))
  let H := max B 1
  let s := 1-(a+4*δ)
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C := max 3 (H^s)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro t ht u hu
  let d := |F t-F u|
  have hd0 : 0 ≤ d := abs_nonneg _
  suffices hh : ∀ r : ℝ, d < r → |t-u| ≤ C*r^s by
    have tend : Tendsto (fun r : ℝ => C*r^s) (𝓝[>] d) (𝓝 (C*d^s)) :=
      ((Real.continuous_rpow_const hs.le).continuousAt.tendsto.const_mul C).mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto tend (eventually_mem_nhdsWithin.mono fun r hr => hh r hr)
  intro r hr
  have hr0 := hd0.trans_lt hr
  by_cases small : H ≤ r⁻¹
  · obtain ⟨⟨M,G⟩,h1⟩ := hB _ ((le_max_left B 1).trans small)
    have hpow : 2 / (r⁻¹)^4 ≤ 2*r := by
      calc
        _ ≤ 2/r⁻¹ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0))
        _ = _ := by rw [div_inv_eq_mul]
    have hM : (M:ℝ)^δ ≤ (r⁻¹)^(4*δ) := by
      rw [Real.rpow_mul (by positivity), show (r⁻¹)^(4:ℝ) = (r⁻¹)^4 by norm_cast]
      exact Real.rpow_le_rpow (by positivity) G.small hd.le
    calc
      _ ≤ _ := G.fine t ht u hu
      _ ≤ (r⁻¹)^a * (r⁻¹)^(4*δ) * (3*r) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hM (by positivity)
        · change d + _ ≤ _
          linarith
        · positivity
        · positivity
      _ = 3*r^s := by
        rw [← Real.rpow_add (by positivity), Real.inv_rpow hr0.le]
        unfold s
        rw [Real.rpow_sub hr0, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hh : 1 ≤ H*r := by
      have hh := (div_lt_iff₀ hr0).mp (show 1/r < H by rw [one_div]; exact lt_of_not_ge small)
      exact hh.le
    calc
      _ ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩
      _ ≤ (H*r)^s := Real.one_le_rpow hh hs.le
      _ = H^s*r^s := Real.mul_rpow hH.le hr0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


theorem dim_of_inverse {F : ℝ → ℝ} {S : Set ℝ} {s C : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hvol : volume S ≠ 0)
    (hb : ∀ t ∈ S, ∀ u ∈ S, |t-u| ≤ C * |F t-F u| ^ s) :
    ENNReal.ofReal s ≤ dimH (F '' S) := by
  have inj : InjOn F S := by
    intro t ht u hu he
    have hh := hb t ht u hu
    rw [he, sub_self,abs_zero,Real.zero_rpow hs.ne',mul_zero] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have hi := inj.leftInvOn_invFunOn
  let c : ℝ≥0 := ⟨C,hC.le⟩
  let r : ℝ≥0 := ⟨s,hs.le⟩
  have hold : HolderOnWith c r (Function.invFunOn F S) (F '' S) := by
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [hi ht,hi hu,edist_dist,edist_dist, Real.dist_eq,Real.dist_eq]
    change _ ≤ (↑c : ℝ≥0∞) * _ ^ s
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le,
        ← ENNReal.ofReal_mul (show 0 ≤ (c:ℝ) from c.2)]
    exact ENNReal.ofReal_le_ofReal (hb t ht u hu)
  have hone : (1:ℝ≥0∞) ≤ dimH S := by
    have hh : μH[((1:ℝ≥0):ℝ)] S ≠ 0 := by
      simpa only [NNReal.coe_one, hausdorffMeasure_real] using hvol
    simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 1) hh
  have hr : 0 < r := hs
  have hdim := hold.dimH_image_le hr
  rw [hi.image_image] at hdim
  have hl := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hr).ne')
    (Or.inl ENNReal.coe_ne_top)).mp (hone.trans hdim)
  rw [one_mul, ← ENNReal.ofReal_coe_nnreal] at hl
  exact hl

#print axioms Direct.inverse_bound
#print axioms Direct.dim_of_inverse
end Direct
