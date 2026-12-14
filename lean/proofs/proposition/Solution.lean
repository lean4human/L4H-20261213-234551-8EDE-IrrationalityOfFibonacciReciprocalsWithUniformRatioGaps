import Target
import ResearchProof

theorem wishpool_solution : wishpool_target_prop := by
  intro n hpos hmono hgap
  obtain ⟨c, hc, hratio⟩ := hgap
  have hcross (k : ℕ) : c * (n k : ℝ) ≤ n (k + 1) :=
    (le_div_iff₀ (by exact_mod_cast hpos k)).mp (hratio k)
  exact Research.irrational_reciprocal_fib_of_ratio_gap n hpos hmono c hc hcross
