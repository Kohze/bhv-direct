import Map
import Count
import Sum
import Sieve
import Inverse
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- Quantitative lower bound for an explicit gap. The ordinary and
mixed exponents are simultaneous constraints at the same point. -/
theorem quantitative {p : ℕ} (hp : p.Prime) {δ a v : ℝ} (hd : 0 < δ)
    (ha : 0 < a) (hs : a + 4*δ < 1) (hv : a+1 < v) (hv' : v < 1+δ) :
    ENNReal.ofReal (1 - (a+4*δ)) ≤
      dimH {x : ℝ | ordinary x ≤ ENNReal.ofReal v ∧
        ENNReal.ofReal (1+δ) ≤ mixed p x} := by
  obtain ⟨F,hF,happrox⟩ := exists_map hp hd ha
  have hc := cost_summable (δ := δ) hp hv (by linarith)
  have he : ∀ᶠ q : ℕ in atTop, volume (event F v q) ≤ ENNReal.ofReal (Cost p δ a v q) := by
    have hg : ∀ᶠ q : ℕ in atTop, ∃ M : ℕ, Grid p F δ a q M :=
      tendsto_natCast_atTop_atTop.eventually hF
    filter_upwards [hg,eventually_ge_atTop 1] with q hq hq1
    obtain ⟨M,G⟩ := hq
    exact event_bound hp hq1 hd (by linarith) (by linarith) G
  obtain ⟨S,hsub,hvol,hord⟩ := sieve hc he
  have hs' : 0 < 1 - (a+4*δ) := by linarith
  obtain ⟨C,hC,hb⟩ := inverse_bound hd hs' hF
  have hdim := dim_of_inverse (F := F) hs' hC hvol
    (fun t ht u hu => hb t (hsub ht) u (hsub hu))
  apply hdim.trans
  apply dimH_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨hord t ht,prime_approx hp (happrox t (hsub ht))⟩

/-- Bugeaud, Haynes and Velani, Section 4.2, for each fixed prime. -/
theorem prediction {p : ℕ} (hp : p.Prime) : dimH (strictSet p) = 1 := by
  have ht := (dimH_mono (subset_univ (strictSet p))).trans_eq Real.dimH_univ
  refine le_antisymm ht ?_
  have hf := (ht.trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal hf]
  apply le_of_forall_lt_imp_le_of_dense
  intro t ht'
  rcases le_or_gt t 0 with hn|hn
  · exact hn.trans ENNReal.toReal_nonneg
  let δ := (1-t)/6
  have hd : 0 < δ := by unfold δ; linarith
  let a := δ/4
  let v := 1+δ/2
  have ha : 0 < a := by unfold a; positivity
  have hs : a + 4*δ < 1 := by unfold a δ; linarith
  have hv : a+1 < v := by unfold a v; linarith
  have hv' : v < 1+δ := by unfold v; linarith
  have hg := quantitative hp hd ha hs hv hv'
  have sub : {x : ℝ | ordinary x ≤ ENNReal.ofReal v ∧
      ENNReal.ofReal (1+δ) ≤ mixed p x} ⊆ strictSet p := by
    rintro x ⟨ho,hm⟩
    exact ho.trans_lt (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hv').trans_le hm)
  have hb := (ENNReal.ofReal_le_iff_le_toReal hf).mp (hg.trans (dimH_mono sub))
  exact le_trans (by unfold a δ; linarith : t ≤ 1 - (a+4*δ)) hb

#print axioms Direct.quantitative
#print axioms Direct.prediction
end Direct
