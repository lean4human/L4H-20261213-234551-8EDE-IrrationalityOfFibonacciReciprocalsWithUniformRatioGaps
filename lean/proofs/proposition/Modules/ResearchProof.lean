import ResearchFoundation

/-
Adapted from Colin Snyder's formalization of Erdos Problem 267,
preserved by Will Blair at https://github.com/williamjblair/lean-proofs
revision 4f915a323443bfb1709a6805a013812016dca88a.
Adaptations update Mathlib calls and split the Lambert series proof into parity cases.

MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.
-/

/-!
# The exact parity content of the nondividing prefix-gcd obstruction
-/

namespace Research

/-- A common divisor of `4n` and `P` fails to divide `n` exactly when `P`
contains one more factor of two than the ordinary gcd of `n` and `P`. -/
theorem gcd_four_mul_not_dvd_iff_two_gcd_dvd
    (n P : ℕ) (hn : 0 < n) :
    ¬(4 * n).gcd P ∣ n ↔ 2 * n.gcd P ∣ P := by
  let d := n.gcd P
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.gcd_pos_of_pos_left P hn
  have hdn : d ∣ n := by dsimp [d]; exact Nat.gcd_dvd_left _ _
  have hdP : d ∣ P := by dsimp [d]; exact Nat.gcd_dvd_right _ _
  constructor
  · contrapose!
    intro hnot
    let a := n / d
    let b := P / d
    have hnFactor : d * a = n := by
      dsimp [a]
      exact Nat.mul_div_cancel' hdn
    have hPFactor : d * b = P := by
      dsimp [b]
      exact Nat.mul_div_cancel' hdP
    have htwoNot : ¬2 ∣ b := by
      intro htwo
      have hmul : d * 2 ∣ P :=
        (Nat.dvd_div_iff_mul_dvd hdP).mp (by simpa [b] using htwo)
      exact hnot (by simpa [mul_comm] using hmul)
    have hbOdd : Odd b := by
      rw [← Nat.not_even_iff_odd]
      simpa [even_iff_two_dvd] using htwoNot
    have hcopAB : a.Coprime b := by
      dsimp [a, b, d]
      exact Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_left P hn)
    have hcop4B : (4 * a).Coprime b := by
      have htwo : (2 : ℕ).Coprime b := Nat.coprime_two_left.mpr hbOdd
      have hfour : (4 : ℕ).Coprime b := by
        simpa using htwo.mul_left htwo
      exact hfour.mul_left hcopAB
    have hgcd : (4 * n).gcd P = d := by
      rw [← hnFactor, ← hPFactor]
      calc
        (4 * (d * a)).gcd (d * b) = (d * (4 * a)).gcd (d * b) := by ring_nf
        _ = d * (4 * a).gcd b := Nat.gcd_mul_left d (4 * a) b
        _ = d := by rw [hcop4B.gcd_eq_one, mul_one]
    rw [hgcd]
    exact hdn
  · intro htwo hgdiv
    have htwoN : 2 * d ∣ 4 * n := by
      exact dvd_trans (Nat.mul_dvd_mul_left 2 hdn)
        (show 2 * n ∣ 4 * n by exact ⟨2, by ring⟩)
    have htwoG : 2 * d ∣ (4 * n).gcd P := by
      apply Nat.dvd_gcd htwoN
      simpa [d] using htwo
    have htwoDn : 2 * d ∣ n := dvd_trans htwoG hgdiv
    have htwoDd : 2 * d ∣ d := by
      have := Nat.dvd_gcd htwoDn (by simpa [d] using htwo)
      simpa [d] using this
    have hle : 2 * d ≤ d := Nat.le_of_dvd hdpos htwoDd
    omega

/-- F-121 rewritten without a negated gcd divisibility: rationality eventually
forces an explicit extra factor of two in the prefix period, or an exact
selected double. -/
theorem eventually_two_targetGcd_dvd_prefix_or_selectedDouble_of_rational
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hrat : (∑' k : ℕ, (Nat.fib (n k) : ℝ)⁻¹) =
      (a : ℝ) / (b : ℝ))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in Filter.atTop,
      2 * (n K).gcd (sharpPrefixPeriod n K) ∣
          sharpPrefixPeriod n K ∨
        ∃ j, K < j ∧ n j = 2 * n K := by
  filter_upwards [eventually_prefixGcd_not_dvd_or_selectedDouble_of_rational
    n hpos hmono c hc hratio a b hb hrat q hqpos hq] with K hK
  rcases hK with hg | hd
  · left
    exact (gcd_four_mul_not_dvd_iff_two_gcd_dvd
      (n K) (sharpPrefixPeriod n K) (hpos K)).mp hg
  · exact Or.inr hd

end Research

/-!
# Two-adic interpretation of the prefix-period obstruction
-/

namespace Research

/-- The ordinary exponent of two in a positive natural. -/
def twoAdicOrder (m : ℕ) : ℕ := m.factorization 2

lemma factorization_two_at_two : Nat.factorization 2 2 = 1 := by
  norm_num [Nat.factorization]

lemma factorization_four_at_two : Nat.factorization 4 2 = 2 := by
  change Nat.factorization (2 ^ 2) 2 = 2
  rw [Nat.factorization_pow]
  norm_num [Nat.factorization]

/-- The parity obstruction is exactly strict growth of the two-adic exponent
from the target to the prefix period. -/
theorem two_mul_gcd_dvd_iff_twoAdicOrder_lt
    (n P : ℕ) (hn : 0 < n) (hP : 0 < P) :
    2 * n.gcd P ∣ P ↔ twoAdicOrder n < twoAdicOrder P := by
  let d := n.gcd P
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.gcd_pos_of_pos_left P hn
  have hdP : d ∣ P := by dsimp [d]; exact Nat.gcd_dvd_right _ _
  have hfacD : d.factorization 2 =
      min (n.factorization 2) (P.factorization 2) := by
    dsimp [d]
    rw [Nat.factorization_gcd (Nat.ne_of_gt hn) (Nat.ne_of_gt hP),
      Finsupp.inf_apply]
  constructor
  · intro hdvd
    have hfac := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (by norm_num) (Nat.ne_of_gt hdpos))
      (Nat.ne_of_gt hP)).mpr hdvd
    have htwo := hfac 2
    rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hdpos),
      Finsupp.add_apply, factorization_two_at_two, hfacD] at htwo
    dsimp [twoAdicOrder]
    omega
  · intro hlt
    apply (Nat.factorization_le_iff_dvd
      (mul_ne_zero (by norm_num) (Nat.ne_of_gt hdpos))
      (Nat.ne_of_gt hP)).mp
    intro p
    rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hdpos),
      Finsupp.add_apply]
    by_cases hp : p = 2
    · subst p
      rw [factorization_two_at_two, hfacD]
      dsimp [twoAdicOrder] at hlt
      omega
    · have htwoZero : Nat.factorization 2 p = 0 := by
        by_cases hprime : Nat.Prime p
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hpdvd
          have hp12 := (Nat.dvd_prime Nat.prime_two).mp hpdvd
          rcases hp12 with hp1 | hp2
          · exact hprime.ne_one hp1
          · exact hp hp2
        · exact Nat.factorization_eq_zero_of_not_prime 2 hprime
      rw [htwoZero, zero_add]
      exact ((Nat.factorization_le_iff_dvd
        (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hP)).mpr hdP) p

/-- Exact two-adic exponent of one sharp Lambert component period. -/
theorem fibLambertPeriod_twoAdicOrder
    (m : ℕ) (hm : 0 < m) :
    twoAdicOrder (fibLambertPeriod m) =
      if Even m then twoAdicOrder m + 1 else 2 := by
  unfold fibLambertPeriod twoAdicOrder
  split_ifs with he
  · rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hm),
      Finsupp.add_apply, factorization_two_at_two]
    omega
  · have htwoNot : ¬2 ∣ m := by
      simpa [even_iff_two_dvd] using he
    have hmzero : m.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd htwoNot
    rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hm),
      Finsupp.add_apply, factorization_four_at_two, hmzero]

/-- If a prefix lcm has two-adic exponent above `v`, one earlier sharp period
already has exponent above `v`. -/
theorem exists_prior_period_twoAdicOrder_gt
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) {K v : ℕ}
    (h : v < twoAdicOrder (sharpPrefixPeriod n K)) :
    ∃ i < K, v < twoAdicOrder (fibLambertPeriod (n i)) := by
  induction K with
  | zero =>
      simp [sharpPrefixPeriod, twoAdicOrder, Nat.factorization] at h
  | succ K ih =>
      have hPpos := sharpPrefixPeriod_pos n hpos K
      have hpPos : 0 < fibLambertPeriod (n K) := by
        unfold fibLambertPeriod
        split <;> nlinarith [hpos K]
      have hmax : v < max
          (twoAdicOrder (sharpPrefixPeriod n K))
          (twoAdicOrder (fibLambertPeriod (n K))) := by
        simpa [sharpPrefixPeriod, twoAdicOrder,
          Nat.factorization_lcm (Nat.ne_of_gt hPpos) (Nat.ne_of_gt hpPos),
          Finsupp.sup_apply] using h
      rcases (lt_max_iff.mp hmax) with hprev | hlast
      · obtain ⟨i, hiK, hi⟩ := ih hprev
        exact ⟨i, by omega, hi⟩
      · exact ⟨K, by omega, hlast⟩

/-- A target is a strict two-adic record once its exponent is at least two and
exceeds every earlier selected exponent. -/
def IsHighTwoAdicRecord (n : ℕ → ℕ) (K : ℕ) : Prop :=
  2 ≤ twoAdicOrder (n K) ∧
    ∀ i < K, twoAdicOrder (n i) < twoAdicOrder (n K)

/-- At a high two-adic record, the extra-prefix-factor branch of F-122 is
impossible. -/
theorem not_two_targetGcd_dvd_prefix_of_highRecord
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (K : ℕ)
    (hrec : IsHighTwoAdicRecord n K) :
    ¬2 * (n K).gcd (sharpPrefixPeriod n K) ∣
      sharpPrefixPeriod n K := by
  intro hdvd
  have hPpos := sharpPrefixPeriod_pos n hpos K
  have hvlt : twoAdicOrder (n K) <
      twoAdicOrder (sharpPrefixPeriod n K) :=
    (two_mul_gcd_dvd_iff_twoAdicOrder_lt
      (n K) (sharpPrefixPeriod n K) (hpos K) hPpos).mp hdvd
  obtain ⟨i, hiK, hi⟩ := exists_prior_period_twoAdicOrder_gt
    n hpos hvlt
  have hv2 := hrec.1
  rw [fibLambertPeriod_twoAdicOrder (n i) (hpos i)] at hi
  split_ifs at hi with hie
  · have hir := hrec.2 i hiK
    omega
  · omega

end Research

/-!
# Rationality forces every late high two-adic record to be doubled
-/

namespace Research

open Filter

/-- The extra-prefix-factor branch is unavailable at a high strict two-adic
record, so F-122 forces its exact double to occur later in the sequence. -/
theorem eventually_highTwoAdicRecord_has_selectedDouble_of_rational
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hrat : (∑' k : ℕ, (Nat.fib (n k) : ℝ)⁻¹) =
      (a : ℝ) / (b : ℝ))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in atTop,
      IsHighTwoAdicRecord n K →
        ∃ j, K < j ∧ n j = 2 * n K := by
  filter_upwards [eventually_two_targetGcd_dvd_prefix_or_selectedDouble_of_rational
    n hpos hmono c hc hratio a b hb hrat q hqpos hq] with K hK
  intro hrec
  rcases hK with hp | hd
  · exact False.elim
      (not_two_targetGcd_dvd_prefix_of_highRecord n hpos K hrec hp)
  · exact hd

end Research

/-!
# Chains with increasing two-adic order and at-most-doubling growth
-/

namespace Research

/-- Increasing two-adic order under an at-most-doubling size bound makes the
odd parts nonincreasing. -/
theorem ordCompl_two_le_of_order_lt_of_le_double
    {x y : ℕ} (hv : twoAdicOrder x < twoAdicOrder y)
    (hxy : y ≤ 2 * x) :
    ordCompl[2] y ≤ ordCompl[2] x := by
  let vx := twoAdicOrder x
  let vy := twoAdicOrder y
  let ox := ordCompl[2] x
  let oy := ordCompl[2] y
  have hxdec : 2 ^ vx * ox = x := by
    simpa [vx, ox, twoAdicOrder] using Nat.ordProj_mul_ordCompl_eq_self x 2
  have hydec : 2 ^ vy * oy = y := by
    simpa [vy, oy, twoAdicOrder] using Nat.ordProj_mul_ordCompl_eq_self y 2
  have hv' : vx < vy := by simpa [vx, vy] using hv
  obtain ⟨d, hvd0⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hv')
  have hvd : vy = vx + 1 + d := by
    simpa [Nat.succ_eq_add_one] using hvd0
  have hfactor : 0 < 2 ^ (vx + 1) := pow_pos (by norm_num) _
  have hcancel : 2 ^ d * oy ≤ ox := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (vx + 1))
    · calc
        2 ^ (vx + 1) * (2 ^ d * oy) = 2 ^ vy * oy := by
          rw [hvd, pow_add]
          ring
        _ = y := hydec
        _ ≤ 2 * x := hxy
        _ = 2 ^ (vx + 1) * ox := by rw [← hxdec, pow_succ]; ring
    · exact hfactor
  have hoy : oy ≤ 2 ^ d * oy :=
    Nat.le_mul_of_pos_left oy (pow_pos (by norm_num) _)
  exact hoy.trans hcancel

/-- If the odd parts are equal, the same hypotheses force exact doubling. -/
theorem eq_two_mul_of_order_lt_of_le_double_of_ordCompl_eq
    {x y : ℕ} (hv : twoAdicOrder x < twoAdicOrder y)
    (hxy : y ≤ 2 * x)
    (hodd : ordCompl[2] y = ordCompl[2] x) :
    y = 2 * x := by
  let vx := twoAdicOrder x
  let vy := twoAdicOrder y
  let o := ordCompl[2] x
  have hxdec : 2 ^ vx * o = x := by
    simpa [vx, o, twoAdicOrder] using Nat.ordProj_mul_ordCompl_eq_self x 2
  have hydec : 2 ^ vy * o = y := by
    simpa [vy, o, twoAdicOrder, hodd] using
      Nat.ordProj_mul_ordCompl_eq_self y 2
  have hv' : vx < vy := by simpa [vx, vy] using hv
  obtain ⟨d, hvd0⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hv')
  have hvd : vy = vx + 1 + d := by
    simpa [Nat.succ_eq_add_one] using hvd0
  apply le_antisymm hxy
  calc
    2 * x = 2 ^ (vx + 1) * o := by rw [← hxdec, pow_succ]; ring
    _ ≤ 2 ^ (vx + 1) * (2 ^ d * o) := by
      gcongr
      exact Nat.le_mul_of_pos_left o (pow_pos (by norm_num) _)
    _ = 2 ^ vy * o := by rw [hvd, pow_add]; ring
    _ = y := hydec

/-- Any positive chain whose two-adic orders strictly rise and whose values grow
by at most a factor two is eventually an exact dyadic orbit. -/
theorem eventually_eq_double_of_twoAdicOrder_strictMono_le_double
    (x : ℕ → ℕ)
    (hv : ∀ t, twoAdicOrder (x t) < twoAdicOrder (x (t + 1)))
    (hbound : ∀ t, x (t + 1) ≤ 2 * x t) :
    ∃ T, ∀ t, T ≤ t → x (t + 1) = 2 * x t := by
  let o : ℕ → ℕ := fun t => ordCompl[2] (x t)
  have hoStep : ∀ t, o (t + 1) ≤ o t := by
    intro t
    exact ordCompl_two_le_of_order_lt_of_le_double (hv t) (hbound t)
  have hoAnti : Antitone o := antitone_nat_of_succ_le hoStep
  obtain ⟨T, hT⟩ := WellFoundedLT.antitone_chain_condition hoAnti
  refine ⟨T, fun t ht => ?_⟩
  apply eq_two_mul_of_order_lt_of_le_double_of_ordCompl_eq
    (hv t) (hbound t)
  exact (hT (t + 1) (by omega)).symm.trans (hT t ht)

end Research

/-!
# Building a record chain from forced selected doubles
-/

namespace Research

/-- Doubling raises the natural two-adic order by exactly one. -/
theorem twoAdicOrder_two_mul (m : ℕ) (hm : 0 < m) :
    twoAdicOrder (2 * m) = twoAdicOrder m + 1 := by
  unfold twoAdicOrder
  rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hm),
    Finsupp.add_apply, factorization_two_at_two]
  omega

/-- The first later position with strictly higher two-adic order, defaulting to
`K` only when no such position exists. -/
noncomputable def nextHigherRecord (n : ℕ → ℕ) (K : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, K < i ∧ twoAdicOrder (n K) < twoAdicOrder (n i)
    then Nat.find h else K

lemma nextHigherRecord_spec (n : ℕ → ℕ) (K : ℕ)
    (h : ∃ i, K < i ∧ twoAdicOrder (n K) < twoAdicOrder (n i)) :
    K < nextHigherRecord n K ∧
      twoAdicOrder (n K) < twoAdicOrder (n (nextHigherRecord n K)) := by
  classical
  rw [nextHigherRecord, dif_pos h]
  exact Nat.find_spec h

lemma nextHigherRecord_le (n : ℕ → ℕ) (K j : ℕ)
    (h : ∃ i, K < i ∧ twoAdicOrder (n K) < twoAdicOrder (n i))
    (hj : K < j ∧ twoAdicOrder (n K) < twoAdicOrder (n j)) :
    nextHigherRecord n K ≤ j := by
  classical
  rw [nextHigherRecord, dif_pos h]
  exact Nat.find_min' h hj

/-- The first higher-order position after a high record is again a high record;
if one candidate lies below twice the current value, so does this first one. -/
theorem nextHigherRecord_is_highRecord_and_le_double
    (n : ℕ → ℕ) (hmono : StrictMono n) (K j : ℕ)
    (hrec : IsHighTwoAdicRecord n K)
    (hjK : K < j)
    (hjv : twoAdicOrder (n K) < twoAdicOrder (n j))
    (hjbound : n j ≤ 2 * n K) :
    IsHighTwoAdicRecord n (nextHigherRecord n K) ∧
      K < nextHigherRecord n K ∧
      n (nextHigherRecord n K) ≤ 2 * n K := by
  let I := nextHigherRecord n K
  have hex : ∃ i, K < i ∧
      twoAdicOrder (n K) < twoAdicOrder (n i) := ⟨j, hjK, hjv⟩
  have hspec := nextHigherRecord_spec n K hex
  have hIj : I ≤ j := by
    dsimp [I]
    exact nextHigherRecord_le n K j hex ⟨hjK, hjv⟩
  have hvalue : n I ≤ 2 * n K :=
    (hmono.monotone hIj).trans hjbound
  have hrecord : IsHighTwoAdicRecord n I := by
    constructor
    · exact hrec.1.trans (hspec.2.le)
    · intro l hlI
      by_cases hlK : l < K
      · exact (hrec.2 l hlK).trans hspec.2
      · by_cases hlEq : l = K
        · simpa [hlEq] using hspec.2
        · have hKl : K < l := by omega
          have hnot : ¬twoAdicOrder (n K) < twoAdicOrder (n l) := by
            intro hlt
            have hIl : I ≤ l := by
              dsimp [I]
              exact nextHigherRecord_le n K l hex ⟨hKl, hlt⟩
            omega
          exact lt_of_le_of_lt (by omega) hspec.2
  exact ⟨hrecord, hspec.1, hvalue⟩

/-- The recursively chosen chain of first higher two-adic records. -/
noncomputable def highRecordChain (n : ℕ → ℕ) (K : ℕ) : ℕ → ℕ
  | 0 => K
  | t + 1 => nextHigherRecord n (highRecordChain n K t)

/-- If every high record after `K₀` has a selected double, then starting from
one such record produces an infinite chain of high records, with increasing
positions and next selected value at most twice the current one. -/
theorem highRecordChain_properties
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K₀ K : ℕ) (hK₀ : K₀ ≤ K) (hrecK : IsHighTwoAdicRecord n K)
    (hdouble : ∀ i, K₀ ≤ i → IsHighTwoAdicRecord n i →
      ∃ j, i < j ∧ n j = 2 * n i) :
    ∀ t,
      K₀ ≤ highRecordChain n K t ∧
      IsHighTwoAdicRecord n (highRecordChain n K t) ∧
      highRecordChain n K t < highRecordChain n K (t + 1) ∧
      n (highRecordChain n K (t + 1)) ≤
        2 * n (highRecordChain n K t) := by
  intro t
  induction t with
  | zero =>
      dsimp [highRecordChain]
      obtain ⟨j, hj, hjeq⟩ := hdouble K hK₀ hrecK
      have hjv : twoAdicOrder (n K) < twoAdicOrder (n j) := by
        rw [hjeq, twoAdicOrder_two_mul (n K) (hpos K)]
        omega
      have hs := nextHigherRecord_is_highRecord_and_le_double
        n hmono K j hrecK hj hjv (by simp [hjeq])
      exact ⟨hK₀, hrecK, hs.2.1, hs.2.2⟩
  | succ t ih =>
      let I := highRecordChain n K (t + 1)
      have hI0 : K₀ ≤ I := ih.1.trans ih.2.2.1.le
      have hIrec : IsHighTwoAdicRecord n I := by
        dsimp [I, highRecordChain]
        obtain ⟨j, hj, hjeq⟩ := hdouble
          (highRecordChain n K t) ih.1 ih.2.1
        have hjv : twoAdicOrder (n (highRecordChain n K t)) <
            twoAdicOrder (n j) := by
          rw [hjeq, twoAdicOrder_two_mul
            (n (highRecordChain n K t)) (hpos _)]
          omega
        exact (nextHigherRecord_is_highRecord_and_le_double n hmono
          (highRecordChain n K t) j ih.2.1 hj hjv
          (by simp [hjeq])).1
      obtain ⟨j, hj, hjeq⟩ := hdouble I hI0 hIrec
      have hjv : twoAdicOrder (n I) < twoAdicOrder (n j) := by
        rw [hjeq, twoAdicOrder_two_mul (n I) (hpos I)]
        omega
      have hs := nextHigherRecord_is_highRecord_and_le_double
        n hmono I j hIrec hj hjv (by simp [hjeq])
      change K₀ ≤ I ∧ IsHighTwoAdicRecord n I ∧
        I < highRecordChain n K (t + 1 + 1) ∧
        n (highRecordChain n K (t + 1 + 1)) ≤ 2 * n I
      simpa [I, highRecordChain] using ⟨hI0, hIrec, hs.2.1, hs.2.2⟩

end Research

/-!
# Unbounded two-adic order forces a complete selected dyadic tail
-/

namespace Research

open Filter
open scoped BigOperators

/-- The selected two-adic orders are unbounded. -/
def UnboundedTwoAdicOrder (n : ℕ → ℕ) : Prop :=
  ∀ V, ∃ K, V < twoAdicOrder (n K)

/-- An unbounded order sequence has a high strict record after every prescribed
position. -/
theorem exists_highTwoAdicRecord_ge_of_unbounded
    (n : ℕ → ℕ) (hunb : UnboundedTwoAdicOrder n) (K₀ : ℕ) :
    ∃ K, K₀ ≤ K ∧ IsHighTwoAdicRecord n K := by
  classical
  let S := ∑ i ∈ Finset.range K₀, twoAdicOrder (n i)
  let V := S + 2
  let K := Nat.find (hunb V)
  have hKspec : V < twoAdicOrder (n K) := Nat.find_spec (hunb V)
  have hK₀ : K₀ ≤ K := by
    by_contra hnot
    have hKK₀ : K < K₀ := by omega
    have hmem : K ∈ Finset.range K₀ := Finset.mem_range.mpr hKK₀
    have hleS : twoAdicOrder (n K) ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum
        (s := Finset.range K₀) (f := fun i => twoAdicOrder (n i))
        (fun i _ => Nat.zero_le _) hmem
    dsimp [V] at hKspec
    omega
  have hrecord : IsHighTwoAdicRecord n K := by
    constructor
    · dsimp [V] at hKspec
      omega
    · intro i hiK
      have hnot : ¬V < twoAdicOrder (n i) := by
        intro hi
        have hKi : K ≤ i := Nat.find_min' (hunb V) hi
        omega
      omega
  exact ⟨K, hK₀, hrecord⟩

/-- Under rationality, unbounded selected two-adic orders force an embedded
complete dyadic tail: there are selected positions `k_s` carrying exactly
`m*2^s`. -/
theorem exists_complete_selected_dyadic_tail_of_rational_of_unboundedOrder
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hrat : (∑' k : ℕ, (Nat.fib (n k) : ℝ)⁻¹) =
      (a : ℝ) / (b : ℝ))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (hunb : UnboundedTwoAdicOrder n) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ s, n (k s) = m * 2 ^ s := by
  have hevent := eventually_highTwoAdicRecord_has_selectedDouble_of_rational
    n hpos hmono c hc hratio a b hb hrat q hqpos hq
  rw [eventually_atTop] at hevent
  obtain ⟨K₀, hdouble⟩ := hevent
  obtain ⟨K, hK₀, hrec⟩ :=
    exists_highTwoAdicRecord_ge_of_unbounded n hunb K₀
  have hprops := highRecordChain_properties
    n hpos hmono K₀ K hK₀ hrec (fun i hi hirec => hdouble i hi hirec)
  let x : ℕ → ℕ := fun t => n (highRecordChain n K t)
  have hv : ∀ t, twoAdicOrder (x t) < twoAdicOrder (x (t + 1)) := by
    intro t
    have ht := hprops t
    have ht1 := hprops (t + 1)
    exact ht1.2.1.2 (highRecordChain n K t) ht.2.2.1
  have hxbound : ∀ t, x (t + 1) ≤ 2 * x t := fun t => (hprops t).2.2.2
  obtain ⟨T, hT⟩ :=
    eventually_eq_double_of_twoAdicOrder_strictMono_le_double x hv hxbound
  let m := x T
  let k : ℕ → ℕ := fun s => highRecordChain n K (T + s)
  have hkmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro s
    dsimp [k]
    exact (hprops (T + s)).2.2.1
  have hformula : ∀ s, n (k s) = m * 2 ^ s := by
    intro s
    induction s with
    | zero => simp [k, m, x]
    | succ s ih =>
        have hstep := hT (T + s) (by omega)
        change n (highRecordChain n K (T + (s + 1))) = m * 2 ^ (s + 1)
        have hidx : T + (s + 1) = (T + s) + 1 := by omega
        rw [hidx]
        change x (T + s + 1) = m * 2 ^ (s + 1)
        rw [hstep]
        change 2 * n (k s) = m * 2 ^ (s + 1)
        rw [ih, pow_succ]
        ring
  refine ⟨m, ?_, k, hkmono, hformula⟩
  dsimp [m, x]
  exact hpos _

end Research

/-!
# Norm gates for an arbitrary fixed quadratic pair
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- If the total principal/conjugate values form one fixed scaled golden pair,
then every pair of normalized residuals has the same denominator. -/
theorem normalized_and_conjugate_residual_mem_pair_of_total_pair
    (C : ℕ → ℤ) (q : ℕ) (T Tconj : ℝ) (N : ℕ) (hq : 0 < q)
    (hpair : InScaledGoldenPair q T Tconj) :
    InScaledGoldenPair q
      (normalizedCoefficientResidual C T N)
      (conjugateCoefficientResidual C Tconj N) := by
  apply InScaledGoldenPair.sub hq
  · exact hpair.powers_mul N
  · apply finset_sum_mem_scaledGoldenPair hq
    intro m hm
    exact int_mul_golden_powers_mem_pair q hq (C m) (N - m)

/-- The sharp matched-block norm obstruction with an arbitrary algebraic total
pair instead of a rational total. -/
theorem selected_matched_block_pair_obstruction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (q : ℕ) (hq : 0 < q) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair q T Tconj)
    (N M L : ℕ)
    (hblock : ∀ t < L,
      selectedFibLambertCoeff n (N + t) =
        selectedFibLambertCoeff n (M + t))
    (hne : coefficientTail (selectedFibLambertCoeff n) N ≠
      coefficientTail (selectedFibLambertCoeff n) M)
    (hsmall :
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (M + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj M) <
      (((q : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  let C := selectedFibLambertCoeff n
  let x : ℝ := coefficientTail C N - coefficientTail C M
  let y : ℝ := conjugateCoefficientResidual C Tconj N -
    conjugateCoefficientResidual C Tconj M
  have hpairN := normalized_and_conjugate_residual_mem_pair_of_total_pair
    C q T Tconj N hq htotal
  have hpairM := normalized_and_conjugate_residual_mem_pair_of_total_pair
    C q T Tconj M hq htotal
  have hresN := normalizedCoefficientResidual_eq_coefficientTail C T hsum N
  have hresM := normalizedCoefficientResidual_eq_coefficientTail C T hsum M
  have hpair : InScaledGoldenPair q x y := by
    dsimp [x, y]
    rw [← hresN, ← hresM]
    exact hpairN.sub hq hpairM
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hlower := hpair.norm_lower hq hx
  have hxupper : |x| ≤
      (φ⁻¹) ^ L *
        (indexCountTailBound n (N + L) +
          indexCountTailBound n (M + L)) :=
    abs_selectedTail_sub_le_indexCount_of_block_eq
      n hpos hmono N M L hblock
  have hyupper : |y| ≤
      indexCountConjugateBound n Tconj N +
        indexCountConjugateBound n Tconj M :=
    abs_selectedConjugateResidual_sub_le_indexCount
      n hpos hmono Tconj N M
  have hpnonneg : 0 ≤
      (φ⁻¹) ^ L *
        (indexCountTailBound n (N + L) +
          indexCountTailBound n (M + L)) :=
    (abs_nonneg x).trans hxupper
  have hproduct : |x| * |y| ≤
      ((φ⁻¹) ^ L *
        (indexCountTailBound n (N + L) +
          indexCountTailBound n (M + L))) *
      (indexCountConjugateBound n Tconj N +
        indexCountConjugateBound n Tconj M) :=
    mul_le_mul hxupper hyupper (abs_nonneg _) hpnonneg
  exact (not_lt_of_ge (hlower.trans hproduct)) hsmall

/-- Sandwiched-mismatch gate for an arbitrary fixed quadratic pair. -/
theorem selected_sandwiched_mismatch_pair_obstruction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (q : ℕ) (hq : 0 < q) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair q T Tconj)
    (N M L J : ℕ)
    (hpre : ∀ t < L,
      selectedFibLambertCoeff n (N + t) =
        selectedFibLambertCoeff n (M + t))
    (hmismatch : selectedFibLambertCoeff n (N + L) ≠
      selectedFibLambertCoeff n (M + L))
    (hpost : ∀ t < J,
      selectedFibLambertCoeff n (N + L + 1 + t) =
        selectedFibLambertCoeff n (M + L + 1 + t))
    (hsmallPost :
      (φ⁻¹) ^ (J + 1) *
        (indexCountTailBound n (N + L + 1 + J) +
          indexCountTailBound n (M + L + 1 + J)) < 1)
    (hsmallPre :
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (M + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj M) <
      (((q : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  apply selected_matched_block_pair_obstruction
    n hpos hmono q hq T Tconj hsum htotal N M L hpre
  · exact selected_coefficientTail_ne_of_sandwiched_mismatch
      n hpos hmono N M L J hpre hmismatch hpost hsmallPost
  · exact hsmallPre

end Research

/-!
# Protected sieve gate for an arbitrary quadratic total pair
-/

namespace Research

open Real goldenRatio

/-- F-066 with an arbitrary fixed scaled golden pair in place of rationality. -/
theorem protected_sandwiched_mismatch_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (K H L J A X R : ℕ) (hA : 0 < A) (hKH : K < H)
    (hperiod : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (htargetPre : ∀ s < L,
      fibLambertCoeff (n K) (A + s + X) =
        fibLambertCoeff (n K) (A + s))
    (htarget : fibLambertCoeff (n K) (A + L + X) ≠
      fibLambertCoeff (n K) (A + L))
    (htargetPost : ∀ s < J,
      fibLambertCoeff (n K) (A + L + 1 + s + X) =
        fibLambertCoeff (n K) (A + L + 1 + s))
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O = compatibleTwoWindowConditions n K H
      (L + 1 + J) A X (4 * n K))
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd (4 * n K)) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) (4 * n K) R).card)
    (hcut : A + (4 * n K) * R + X + (L + 1 + J) < n H)
    (hsmallPost : ∀ t < R,
      let N := A + (4 * n K) * t
      (φ⁻¹) ^ (J + 1) *
        (indexCountTailBound n (N + L + 1 + J) +
          indexCountTailBound n (N + X + L + 1 + J)) < 1)
    (hsmallPre : ∀ t < R,
      let N := A + (4 * n K) * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  obtain ⟨t, htR, hav⟩ :=
    exists_two_windows_avoiding_all_later_indices_protected
      n hpos hmono K H (L + 1 + J) A X (4 * n K) R
      hA hKH C O hpartition hbudget hcut
  let N := A + (4 * n K) * t
  have htransport (u : ℕ) :
      fibLambertCoeff (n K) (N + u) = fibLambertCoeff (n K) (A + u) := by
    have hp := fibLambertCoeff_add_period_mul (n K) (A + u) t
    simpa [N, add_assoc, add_comm, add_left_comm, mul_comm] using hp
  have htransportX (u : ℕ) :
      fibLambertCoeff (n K) (N + u + X) =
        fibLambertCoeff (n K) (A + u + X) := by
    have hp := fibLambertCoeff_add_period_mul (n K) (A + u + X) t
    simpa [N, add_assoc, add_comm, add_left_comm, mul_comm] using hp
  have htargetPreN : ∀ s < L,
      fibLambertCoeff (n K) (N + s + X) =
        fibLambertCoeff (n K) (N + s) := by
    intro s hs
    rw [htransportX, htransport]
    exact htargetPre s hs
  have htargetN : fibLambertCoeff (n K) (N + L + X) ≠
      fibLambertCoeff (n K) (N + L) := by
    rw [htransportX, htransport]
    exact htarget
  have htargetPostN : ∀ s < J,
      fibLambertCoeff (n K) (N + L + 1 + s + X) =
        fibLambertCoeff (n K) (N + L + 1 + s) := by
    intro s hs
    have hx := htransportX (L + 1 + s)
    have hxbase := htransport (L + 1 + s)
    calc
      fibLambertCoeff (n K) (N + L + 1 + s + X) =
          fibLambertCoeff (n K) (A + L + 1 + s + X) := by
            simpa [add_assoc] using hx
      _ = fibLambertCoeff (n K) (A + L + 1 + s) := htargetPost s hs
      _ = fibLambertCoeff (n K) (N + L + 1 + s) := by
        simpa [add_assoc] using hxbase.symm
  have hpat := sandwiched_mismatch_of_minimalPeriod_and_avoidance
    n hpos hmono K L J N X hperiod htargetPreN htargetN htargetPostN hav
  apply selected_sandwiched_mismatch_pair_obstruction
    n hpos hmono qden hqden T Tconj hsum htotal N (N + X) L J
  · intro s hs
    simpa [add_assoc, add_comm, add_left_comm] using (hpat.1 s hs).symm
  · simpa [add_assoc, add_comm, add_left_comm] using ne_comm.mp hpat.2.1
  · intro s hs
    simpa [add_assoc, add_comm, add_left_comm] using (hpat.2.2 s hs).symm
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPost t htR
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPre t htR

/-- Uniform cutoff norm bounds with an arbitrary conjugate total and lattice
denominator. -/
theorem uniform_protected_pair_norm_bounds_of_cutoff
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (Tconj : ℝ)
    (K H L J A X R : ℕ)
    (hcut : A + (4 * n K) * R + X + (L + 1 + J) < n H)
    (hpostCap :
      (φ⁻¹) ^ (J + 1) * (2 * cutoffTailCap H) < 1)
    (hpreCap :
      (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    (∀ t < R,
      let N := A + (4 * n K) * t
      (φ⁻¹) ^ (J + 1) *
        (indexCountTailBound n (N + L + 1 + J) +
          indexCountTailBound n (N + X + L + 1 + J)) < 1) ∧
    (∀ t < R,
      let N := A + (4 * n K) * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) := by
  have hp : 0 < 4 * n K := by nlinarith [hpos K]
  have htailCapNonneg := cutoffTailCap_nonneg H
  have hconjCapNonneg := cutoffConjugateCap_nonneg Tconj H
  constructor
  · intro t ht
    let N := A + (4 * n K) * t
    have hpt : (4 * n K) * t < (4 * n K) * R :=
      (Nat.mul_lt_mul_left hp).mpr ht
    have hx₁ : N + L + 1 + J < n H := by dsimp [N]; omega
    have hx₂ : N + X + L + 1 + J < n H := by dsimp [N]; omega
    have hb₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₁
    have hb₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₂
    calc
      (φ⁻¹) ^ (J + 1) *
          (indexCountTailBound n (N + L + 1 + J) +
            indexCountTailBound n (N + X + L + 1 + J)) ≤
        (φ⁻¹) ^ (J + 1) * (2 * cutoffTailCap H) := by
          gcongr
          linarith
      _ < 1 := hpostCap
  · intro t ht
    let N := A + (4 * n K) * t
    have hpt : (4 * n K) * t < (4 * n K) * R :=
      (Nat.mul_lt_mul_left hp).mpr ht
    have hxN : N < n H := by dsimp [N]; omega
    have hxNX : N + X < n H := by dsimp [N]; omega
    have hxL : N + L < n H := by dsimp [N]; omega
    have hxXL : N + X + L < n H := by dsimp [N]; omega
    have ht₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxL
    have ht₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxXL
    have hc₁ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxN
    have hc₂ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxNX
    have htailSum :
        indexCountTailBound n (N + L) +
          indexCountTailBound n (N + X + L) ≤ 2 * cutoffTailCap H := by
      linarith
    have hconjSum :
        indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X) ≤
        2 * cutoffConjugateCap Tconj H := by linarith
    have hconjSumNonneg : 0 ≤
        indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X) := by
      unfold indexCountConjugateBound
      have hden : 0 < 1 - φ⁻¹ := sub_pos.mpr
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
      positivity
    have hfirstNonneg : 0 ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) := by positivity
    calc
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (indexCountConjugateBound n Tconj N +
            indexCountConjugateBound n Tconj (N + X)) := by
          gcongr
      _ ≤ (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (2 * cutoffConjugateCap Tconj H) :=
        mul_le_mul_of_nonneg_left hconjSum hfirstNonneg
      _ < (((qden : ℕ) : ℝ)⁻¹) ^ 2 := hpreCap

end Research

/-!
# Logarithmic protected cutoff for arbitrary quadratic totals
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- F-102 with an arbitrary fixed scaled golden total pair. -/
theorem logarithmic_adaptive_protected_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (K G B L J X r v : ℕ) (hKG : K < G) (hB : 0 < B)
    (hvalues : ∀ j, K < j → j < G → n j ≤ B)
    (hL : L < n K) (hJ : J < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrlt : r < 2 * n K)
    (hrLeft : L < r) (hrRight : r + J < 2 * n K)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J)
    (hprefix : sharpPrefixPeriod n K ∣ X)
    (hnoDouble : ∀ j, K < j → j < G → n j ≠ 2 * n K)
    (hdensity :
      let W := L + 1 + J
      let d := (laterPositionRange K G).card
      (8 : ℝ) * ((2 * d + 1) * (2 * d + 2) : ℕ) *
        (W ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1)
    (hpostCap :
      let A := n K - L
      let W := L + 1 + J
      let p := 4 * n K
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let Mmax := B ^ (2 * d)
      let U := A + p * Mmax + X + W
      let V := 4 * p * Dmax * W
      let A₀ := U + V * G
      let B₀ := V * q
      let N := A₀ + B₀ + 1
      let t := Nat.clog 2 N
      let H := G + q * (4 * t + 4)
      (φ⁻¹) ^ (J + 1) * (2 * cutoffTailCap H) < 1)
    (hpreCap :
      let A := n K - L
      let W := L + 1 + J
      let p := 4 * n K
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let Mmax := B ^ (2 * d)
      let U := A + p * Mmax + X + W
      let V := 4 * p * Dmax * W
      let A₀ := U + V * G
      let B₀ := V * q
      let N := A₀ + B₀ + 1
      let t := Nat.clog 2 N
      let H := G + q * (4 * t + 4)
      (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let d := (laterPositionRange K G).card
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := B ^ (2 * d)
  let U := A + p * Mmax + X + W
  let V := 4 * p * Dmax * W
  let A₀ := U + V * G
  let B₀ := V * q
  let N := A₀ + B₀ + 1
  let t := Nat.clog 2 N
  let H := G + q * (4 * t + 4)
  let C0 := nearHalfCenterConditions n K G W A X p L sR
  let O := compatibleTwoWindowConditions n K H W A X p \ C0
  have hcert := exists_logarithmic_adaptive_partialCenter_budget
    n hpos hmono c hc hratio q hq K G B L J X r v hKG hB hvalues
      hL hX hv hrUpper hsRWindow hnoDouble hdensity
  change ∃ R : ℕ, 0 < R ∧
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      A + p * R + X + W < n H at hcert
  obtain ⟨R, hR, hbudget, hcut⟩ := hcert
  have hA : 0 < A := by dsimp [A]; omega
  have hGH : G ≤ H := by dsimp [H]; omega
  have hKH : K < H := lt_of_lt_of_le hKG hGH
  have hrmod : r = X % (2 * n K) := by
    rw [hX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
  have htarget := target_component_sandwiched_pattern
    (n K) L J X r (hpos K) hL hJ hrmod hrLeft hrRight
  have hperiod : ∀ k < K, fibLambertPeriod (n k) ∣ X := by
    intro k hk
    exact dvd_trans (fibLambertPeriod_dvd_sharpPrefixPeriod n hk) hprefix
  have hCsub : C0 ⊆ compatibleTwoWindowConditions n K H W A X p := by
    intro u hu
    have huG := (Finset.mem_filter.mp hu).1
    have huGdata := Finset.mem_filter.mp huG
    apply Finset.mem_filter.mpr
    refine ⟨?_, huGdata.2⟩
    have huOuter := Finset.mem_product.mp huGdata.1
    have huInner := Finset.mem_product.mp huOuter.1
    have hjData := Finset.mem_filter.mp huInner.1
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, huInner.2⟩, huOuter.2⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le
      (Finset.mem_range.mp hjData.1) hGH), hjData.2⟩
  have hpartition : C0 ∪ O =
      compatibleTwoWindowConditions n K H W A X p :=
    Finset.union_sdiff_of_subset hCsub
  have hnorm := uniform_protected_pair_norm_bounds_of_cutoff
    n hpos hmono qden Tconj K H L J A X R
    (by simpa [p, W] using hcut)
    (by simpa [A, W, p, d, Dmax, Mmax, U, V, A₀, B₀, N, t, H]
      using hpostCap)
    (by simpa [A, W, p, d, Dmax, Mmax, U, V, A₀, B₀, N, t, H]
      using hpreCap)
  exact protected_sandwiched_mismatch_pair_contradiction
    n hpos hmono qden hqden T Tconj hsum htotal
      K H L J A X R hA hKH hperiod
      htarget.1 htarget.2.1 htarget.2.2 C0 O hpartition
      (by simpa [p] using hbudget)
      (by simpa [p, W] using hcut) hnorm.1 hnorm.2

end Research

/-!
# Favorable explicit-target gate for arbitrary quadratic totals
-/

namespace Research

open Real goldenRatio

/-- F-120's explicit-target favorable gate for an arbitrary fixed scaled
golden total pair. -/
theorem favorable_explicitTarget_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (K w X r v : ℕ) (hwpos : 0 < w)
    (hPX : sharpPrefixPeriod n K ∣ X)
    (hXbound : X < (4 * n K) * sharpPrefixPeriod n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrlt : r < 2 * n K)
    (hrLeft : w < r) (hrRight : r + w < 2 * n K)
    (hrUpper : r ≤ n K + w)
    (hsRWindow : n K + w - r < w + 1 + w)
    (hnoDouble : ∀ j, K < j → n j ≠ 2 * n K)
    (hfirst :
      let W := w + 1 + w
      (5184 : ℝ) * q ^ 2 *
        (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < n K)
    (hsecond :
      let W := w + 1 + w
      (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < W ^ 5)
    (hcaps :
      let P := sharpPrefixPeriod n K
      let W := w + 1 + w
      let B := n K * W ^ 8
      let Q := 8 * q * W
      ∀ X G,
        X < (4 * n K) * P →
        G ≤ K + Q →
        (laterPositionRange K G).card ≤ Q →
        let H := adaptiveLogCutoffPosition n K G B w w X q
        (φ⁻¹) ^ (w + 1) * (2 * cutoffTailCap H) < 1 ∧
        (φ⁻¹) ^ w * (2 * cutoffTailCap H) *
          (2 * cutoffConjugateCap Tconj H) <
          (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  let P := sharpPrefixPeriod n K
  let W := w + 1 + w
  let B := n K * W ^ 8
  let Q := 8 * q * W
  have hWpos : 0 < W := by dsimp [W]; omega
  have hmpos := hpos K
  obtain ⟨G, hKG, hBG, hvalues, hGbound, hdBound⟩ :=
    exists_polynomial_threshold_package
      n hpos hmono c hc hratio q hq K W hWpos
  let d := (laterPositionRange K G).card
  have hBpos : 0 < B := by
    dsimp [B]
    exact mul_pos hmpos (pow_pos hWpos _)
  have hsimple := polynomial_threshold_simple_density_of_bounds
    c hc q W (n K) hqpos hWpos hmpos
    (by simpa [W] using hfirst) (by simpa [W] using hsecond)
  have hdensity := adaptive_density_of_polynomial_threshold
    n hpos c hc q K G W d hWpos
      (by simpa [d, Q] using hdBound)
      (by simpa [B] using hBG)
      (by simpa [B, Q] using hsimple)
  have hcap := hcaps X G
    (by simpa [P] using hXbound)
    (by simpa [Q] using hGbound)
    (by simpa [Q, d] using hdBound)
  apply logarithmic_adaptive_protected_pair_contradiction
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal q hq
      K G B w w X r v hKG hBpos hvalues
  · omega
  · omega
  · exact hX
  · exact hv
  · exact hrlt
  · exact hrLeft
  · exact hrRight
  · exact hrUpper
  · exact hsRWindow
  · exact hPX
  · intro j hKj _hjG
    exact hnoDouble j hKj
  · simpa [W, d] using hdensity
  · simpa [P, W, B, Q, adaptiveLogCutoffPosition, d] using hcap.1
  · simpa [P, W, B, Q, adaptiveLogCutoffPosition, d] using hcap.2

end Research

/-!
# Exact-half structural dichotomy for arbitrary quadratic totals
-/

namespace Research

open Filter Topology Real goldenRatio

/-- F-121 for an arbitrary fixed scaled golden total pair. -/
theorem eventually_prefixGcd_not_dvd_or_selectedDouble_of_pair
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in atTop,
      ¬(4 * n K).gcd (sharpPrefixPeriod n K) ∣ n K ∨
        ∃ j, K < j ∧ n j = 2 * n K := by
  let ε : ℝ := (((qden : ℕ) : ℝ)⁻¹) ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hevent : ∀ᶠ w : ℕ in atTop,
      2 ≤ w ∧
      (let W : ℕ := w + 1 + w
       (5184 : ℝ) * q ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < (w : ℝ) ^ 8 ∧
          (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < (W : ℝ) ^ 5) ∧
      ((φ⁻¹) ^ (w + 1) *
            (2 * cutoffTailCap (favorableWindowCutoffBound q w)) < 1 ∧
        (φ⁻¹) ^ w *
            (2 * cutoffTailCap (favorableWindowCutoffBound q w)) *
            (2 * cutoffConjugateCap Tconj
              (favorableWindowCutoffBound q w)) < ε) := by
    exact (eventually_ge_atTop 2).and
      ((eventually_polynomialDensity_window c hc q).and
        (eventually_favorableWindow_normCaps q Tconj ε hε))
  have hroot := tendsto_targetEighthRoot_atTop n hmono
  filter_upwards [hroot.eventually hevent] with K hK
  let w := targetEighthRoot n K
  change ¬(4 * n K).gcd (sharpPrefixPeriod n K) ∣ n K ∨
    ∃ j, K < j ∧ n j = 2 * n K
  by_contra hstruct
  push Not at hstruct
  rcases hstruct with ⟨hgdiv, hnoDouble⟩
  have hw : 2 ≤ w := hK.1
  have hd := hK.2.1
  have hncap := hK.2.2
  have hlow : w ^ 8 ≤ n K := targetEighthRoot_pow_le n K
  have hupp : n K ≤ (w + 1) ^ 8 :=
    (target_lt_eighthRoot_add_one_pow n K).le
  have h2w_sq : 2 * w ≤ w ^ 2 := by nlinarith
  have hsquare_eighth : w ^ 2 < w ^ 8 :=
    Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hwindow : 2 * w < n K :=
    (h2w_sq.trans_lt hsquare_eighth).trans_le hlow
  obtain ⟨hfirst, hsecond⟩ := polynomialDensity_of_window_le_target
    c q w (n K) hd.1 hd.2 hlow
  obtain ⟨X, r, v, hPX, hXbound, hX, hv, _hrpos, hrlt,
      hrLeft, hrRight, hrUpper, hsRWindow⟩ :=
    exists_exactHalf_symmetric_window_package
      (sharpPrefixPeriod n K) (n K) w (hpos K) hwindow hgdiv
  apply favorable_explicitTarget_pair_contradiction
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq K w X r v (by omega) hPX hXbound hX hv hrlt
      hrLeft hrRight hrUpper hsRWindow hnoDouble hfirst hsecond
  let P := sharpPrefixPeriod n K
  let W := w + 1 + w
  let B := n K * W ^ 8
  let Q := 8 * q * W
  dsimp only
  intro X' G hX' hG hdG
  let H := adaptiveLogCutoffPosition n K G B w w X' q
  have hHupper : H ≤ favorableCutoffUpper n K w q := by
    exact adaptiveLogCutoffPosition_le_favorableCutoffUpper
      n hpos K w q X' G (by omega)
        (by simpa [P] using hX')
        (by simpa [Q, W] using hG)
        (by simpa [Q, W] using hdG)
  have hUpperWindow : favorableCutoffUpper n K w q ≤
      favorableWindowCutoffBound q w :=
    favorableCutoffUpper_le_windowCutoffBound n hpos hmono K w q hupp
  exact favorable_normCaps_of_windowCutoffBound
    Tconj q w H (hHupper.trans hUpperWindow) hncap.1
      (by simpa only [ε] using hncap.2)

end Research

/-!
# Unbounded two-adic order under an arbitrary quadratic total
-/

namespace Research

open Filter
open Real goldenRatio

/-- Every sufficiently late high record is doubled whenever the total is a
fixed scaled golden pair. -/
theorem eventually_highTwoAdicRecord_has_selectedDouble_of_pair
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in atTop,
      IsHighTwoAdicRecord n K →
        ∃ j, K < j ∧ n j = 2 * n K := by
  filter_upwards [eventually_prefixGcd_not_dvd_or_selectedDouble_of_pair
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq] with K hK
  intro hrec
  rcases hK with hg | hd
  · have hp : 2 * (n K).gcd (sharpPrefixPeriod n K) ∣
        sharpPrefixPeriod n K :=
      (gcd_four_mul_not_dvd_iff_two_gcd_dvd
        (n K) (sharpPrefixPeriod n K) (hpos K)).mp hg
    exact False.elim
      (not_two_targetGcd_dvd_prefix_of_highRecord n hpos K hrec hp)
  · exact hd

/-- Under any fixed scaled golden total pair, unbounded selected two-adic order
forces an embedded complete dyadic tail. -/
theorem exists_complete_selected_dyadic_tail_of_pair_of_unboundedOrder
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (hunb : UnboundedTwoAdicOrder n) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ s, n (k s) = m * 2 ^ s := by
  have hevent := eventually_highTwoAdicRecord_has_selectedDouble_of_pair
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal q hqpos hq
  rw [eventually_atTop] at hevent
  obtain ⟨K₀, hdouble⟩ := hevent
  obtain ⟨K, hK₀, hrec⟩ :=
    exists_highTwoAdicRecord_ge_of_unbounded n hunb K₀
  have hprops := highRecordChain_properties
    n hpos hmono K₀ K hK₀ hrec (fun i hi hirec => hdouble i hi hirec)
  let x : ℕ → ℕ := fun t => n (highRecordChain n K t)
  have hv : ∀ t, twoAdicOrder (x t) < twoAdicOrder (x (t + 1)) := by
    intro t
    have ht := hprops t
    have ht1 := hprops (t + 1)
    exact ht1.2.1.2 (highRecordChain n K t) ht.2.2.1
  have hxbound : ∀ t, x (t + 1) ≤ 2 * x t := fun t => (hprops t).2.2.2
  obtain ⟨R, hR⟩ :=
    eventually_eq_double_of_twoAdicOrder_strictMono_le_double x hv hxbound
  let m := x R
  let k : ℕ → ℕ := fun s => highRecordChain n K (R + s)
  have hkmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro s
    exact (hprops (R + s)).2.2.1
  have hformula : ∀ s, n (k s) = m * 2 ^ s := by
    intro s
    induction s with
    | zero => simp [k, m, x]
    | succ s ih =>
        have hstep := hR (R + s) (by omega)
        change n (highRecordChain n K (R + (s + 1))) = m * 2 ^ (s + 1)
        have hidx : R + (s + 1) = (R + s) + 1 := by omega
        rw [hidx]
        change x (R + s + 1) = m * 2 ^ (s + 1)
        rw [hstep]
        change 2 * n (k s) = m * 2 ^ (s + 1)
        rw [ih, pow_succ]
        ring
  refine ⟨m, ?_, k, hkmono, hformula⟩
  exact hpos _

end Research

/-!
# Enumerating the complement of a selected position subsequence
-/

namespace Research

open Filter Topology

/-- Increasing enumeration of the positions outside the range of `k`. -/
noncomputable def complementPositionSequence (k : ℕ → ℕ) : ℕ → ℕ :=
  Nat.nth (fun i => i ∉ Set.range k)

/-- Deleting an infinite position subsequence and enumerating the remaining
positions. -/
noncomputable def deletePositionSubsequence
    (n k : ℕ → ℕ) : ℕ → ℕ :=
  fun t => n (complementPositionSequence k t)

lemma complementPositionSequence_strictMono
    (k : ℕ → ℕ)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) :
    StrictMono (complementPositionSequence k) := by
  exact Nat.nth_strictMono hinf

lemma complementPositionSequence_not_mem_range
    (k : ℕ → ℕ)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) (t : ℕ) :
    complementPositionSequence k t ∉ Set.range k := by
  exact Nat.nth_mem_of_infinite hinf t

lemma range_complementPositionSequence
    (k : ℕ → ℕ)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) :
    Set.range (complementPositionSequence k) = (Set.range k)ᶜ := by
  exact Nat.range_nth_of_infinite hinf

/-- The complement enumeration preserves positivity and strict increase. -/
theorem deletePositionSubsequence_pos_strictMono
    (n k : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) :
    (∀ t, 0 < deletePositionSubsequence n k t) ∧
      StrictMono (deletePositionSubsequence n k) := by
  constructor
  · intro t
    exact hpos _
  · exact hmono.comp (complementPositionSequence_strictMono k hinf)

/-- A real ratio gap is inherited by every infinite complement subsequence. -/
theorem deletePositionSubsequence_ratioGap
    (n k : ℕ → ℕ) (hmono : StrictMono n)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite)
    (c : ℝ) (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1)) :
    ∀ t, c * (deletePositionSubsequence n k t : ℝ) ≤
      deletePositionSubsequence n k (t + 1) := by
  intro t
  let e := complementPositionSequence k
  have he : e t < e (t + 1) :=
    (complementPositionSequence_strictMono k hinf) (Nat.lt_succ_self t)
  have hstep : e t + 1 ≤ e (t + 1) := he
  have hnle : n (e t + 1) ≤ n (e (t + 1)) := hmono.monotone hstep
  have hnleR : (n (e t + 1) : ℝ) ≤ n (e (t + 1)) := by exact_mod_cast hnle
  exact (hratio (e t)).trans hnleR

/-- Exact absolutely-convergent partition of a series into a strictly
increasing selected position subsequence and its infinite complement. -/
theorem tsum_range_add_tsum_complement
    (f : ℕ → ℝ) (hf : Summable f)
    (k : ℕ → ℕ) (hk : StrictMono k)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) :
    (∑' s : ℕ, f (k s)) +
      (∑' t : ℕ, f (complementPositionSequence k t)) =
        ∑' i : ℕ, f i := by
  let S : Set ℕ := Set.range k
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl S
  have htail : (∑' s : ℕ, f (k s)) = ∑' x : S, f x := by
    let e : ℕ ≃ S := Equiv.ofInjective k hk.injective
    calc
      (∑' s : ℕ, f (k s)) = ∑' s : ℕ, f (e s) := by
        apply tsum_congr
        intro s
        change f (k s) = f ((Equiv.ofInjective k hk.injective s : S).val)
        congr 1
      _ = ∑' x : S, f x := e.tsum_eq (fun x : S => f x)
  let C : Set ℕ := {i : ℕ | i ∉ Set.range k}
  have hCinf : C.Infinite := by simpa [C] using hinf
  have hcomp : (∑' t : ℕ, f (complementPositionSequence k t)) =
      ∑' x : C, f x := by
    let e : ℕ ≃o C := @Nat.Subtype.orderIsoOfNat C hCinf.to_subtype
    have heq (t : ℕ) : complementPositionSequence k t = (e t : ℕ) := by
      dsimp [complementPositionSequence, e, C, S]
      exact Nat.nth_apply_eq_orderIsoOfNat hinf t
    calc
      (∑' t : ℕ, f (complementPositionSequence k t)) =
          ∑' t : ℕ, f (e t) := by
        apply tsum_congr
        intro t
        rw [heq]
      _ = ∑' x : C, f x := e.toEquiv.tsum_eq (fun x : C => f x)
  have hCS : C = (Sᶜ : Set ℕ) := by
    ext i
    simp [C, S]
  rw [hCS] at hcomp
  rw [htail, hcomp]
  exact hsplit

end Research

/-!
# Dyadic telescoping series

The analytic core of Millin's reciprocal-Fibonacci identity.  Kept independent
of the open target in `Research.Basic`, so this file can be checked with
`lake --wfail build +Research.Dyadic`.
-/

namespace Research

open Filter Topology
open scoped BigOperators

/-- The elementary dyadic telescoping identity. -/
theorem hasSum_dyadic_telescoping (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => x ^ (2 ^ j) / (1 - x ^ (2 ^ (j + 1)))) (x / (1 - x)) := by
  let u : ℕ → ℝ := fun j => x ^ (2 ^ j) / (1 - x ^ (2 ^ j))
  have hpow : Tendsto (fun j : ℕ => x ^ (2 ^ j)) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hu : Tendsto u atTop (𝓝 0) := by
    have hden : Tendsto (fun j : ℕ => 1 - x ^ (2 ^ j)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    change Tendsto
      ((fun j : ℕ => x ^ (2 ^ j)) / (fun j : ℕ => 1 - x ^ (2 ^ j)))
      atTop (𝓝 0)
    convert hpow.div hden (by norm_num : (1 - 0 : ℝ) ≠ 0) using 1
    norm_num
  have hden_pos (j : ℕ) : 0 < 1 - x ^ (2 ^ j) := by
    have hp : x ^ (2 ^ j) < 1 := pow_lt_one₀ hx0 hx1 (by positivity)
    linarith
  have hterm (j : ℕ) :
      x ^ (2 ^ j) / (1 - x ^ (2 ^ (j + 1))) = u j - u (j + 1) := by
    have hpow2 : x ^ (2 ^ (j + 1)) = (x ^ (2 ^ j)) ^ 2 := by
      rw [pow_succ, pow_mul]
    dsimp [u]
    rw [hpow2]
    have h₁ : 1 - x ^ (2 ^ j) ≠ 0 := ne_of_gt (hden_pos j)
    have h₂ : 1 - (x ^ (2 ^ j)) ^ 2 ≠ 0 := by
      rw [← hpow2]
      exact ne_of_gt (hden_pos (j + 1))
    field_simp
    ring
  have hnonneg (j : ℕ) : 0 ≤ x ^ (2 ^ j) / (1 - x ^ (2 ^ (j + 1))) := by
    exact div_nonneg (pow_nonneg hx0 _) (le_of_lt (hden_pos (j + 1)))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htel (N : ℕ) :
      (∑ j ∈ Finset.range N, x ^ (2 ^ j) / (1 - x ^ (2 ^ (j + 1)))) = u 0 - u N := by
    calc
      _ = ∑ j ∈ Finset.range N, (u j - u (j + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j
      _ = u 0 - u N := Finset.sum_range_sub' u N
  have hlim : Tendsto (fun N : ℕ => u 0 - u N) atTop (𝓝 (u 0 - 0)) :=
    tendsto_const_nhds.sub hu
  simpa [htel, u] using hlim

open Real goldenRatio

/-- Binet's formula rewritten as a positive geometric fraction at an even
Fibonacci index. -/
theorem inv_fib_two_mul (r : ℕ) (hr : 0 < r) :
    (Nat.fib (2 * r) : ℝ)⁻¹ =
      √5 * (φ⁻¹) ^ (2 * r) / (1 - ((φ⁻¹) ^ (2 * r)) ^ 2) := by
  have hpsi : ψ = -φ⁻¹ := by
    linarith [Real.inv_goldenRatio]
  have hpsi_pow : ψ ^ (2 * r) = (φ⁻¹) ^ (2 * r) := by
    rw [hpsi, pow_mul, pow_mul]
    congr 1
    ring
  have hphi_ne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hunit : φ ^ (2 * r) * (φ⁻¹) ^ (2 * r) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hphi_ne)]
  have hinv0 : 0 ≤ φ⁻¹ := le_of_lt (inv_pos.mpr Real.goldenRatio_pos)
  have hinv1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hy1 : (φ⁻¹) ^ (2 * r) < 1 :=
    pow_lt_one₀ hinv0 hinv1
      (Nat.ne_of_gt (Nat.mul_pos (by norm_num : 0 < (2 : ℕ)) hr))
  have hy0 : 0 ≤ (φ⁻¹) ^ (2 * r) := pow_nonneg hinv0 _
  have hden : 1 - ((φ⁻¹) ^ (2 * r)) ^ 2 ≠ 0 := by
    have hsquare : ((φ⁻¹) ^ (2 * r)) ^ 2 < 1 :=
      pow_lt_one₀ hy0 hy1 (by norm_num : (2 : ℕ) ≠ 0)
    linarith
  apply inv_eq_of_mul_eq_one_right
  rw [Real.coe_fib_eq, hpsi_pow]
  have hsqrt : √5 ≠ 0 := by positivity
  calc
    ((φ ^ (2 * r) - (φ⁻¹) ^ (2 * r)) / √5) *
        (√5 * (φ⁻¹) ^ (2 * r) / (1 - ((φ⁻¹) ^ (2 * r)) ^ 2)) =
        (φ ^ (2 * r) * (φ⁻¹) ^ (2 * r) - ((φ⁻¹) ^ (2 * r)) ^ 2) /
          (1 - ((φ⁻¹) ^ (2 * r)) ^ 2) := by
            field_simp [hsqrt, hden]
    _ = 1 := by rw [hunit]; exact div_self hden

/-- The reciprocal Fibonacci numbers on every dyadic orbit beginning at a
positive even index have the explicit quadratic sum given below. -/
theorem hasSum_reciprocal_fib_dyadic_even (r : ℕ) (hr : 0 < r) :
    HasSum (fun j : ℕ => (Nat.fib (2 * (r * 2 ^ j)) : ℝ)⁻¹)
      (√5 * ((φ⁻¹) ^ (2 * r) / (1 - (φ⁻¹) ^ (2 * r)))) := by
  let x : ℝ := (φ⁻¹) ^ (2 * r)
  have hinv0 : 0 ≤ φ⁻¹ := le_of_lt (inv_pos.mpr Real.goldenRatio_pos)
  have hinv1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hx0 : 0 ≤ x := pow_nonneg hinv0 _
  have hx1 : x < 1 := by
    exact pow_lt_one₀ hinv0 hinv1
      (Nat.ne_of_gt (Nat.mul_pos (by norm_num : 0 < (2 : ℕ)) hr))
  have hscaled := (hasSum_dyadic_telescoping x hx0 hx1).const_smul √5
  have hscaled' :
      HasSum (fun j : ℕ => √5 * (x ^ (2 ^ j) / (1 - x ^ (2 ^ (j + 1)))))
        (√5 * (x / (1 - x))) := by
    simpa only [smul_eq_mul] using hscaled
  apply hscaled'.congr_fun
  intro j
  rw [inv_fib_two_mul (r * 2 ^ j) (Nat.mul_pos hr (by positivity))]
  have hexp : 2 * (r * 2 ^ j) = (2 * r) * 2 ^ j := by ring
  have hnext : x ^ (2 ^ (j + 1)) = (x ^ (2 ^ j)) ^ 2 := by
    rw [pow_succ, pow_mul]
  rw [hexp, pow_mul, ← hnext]
  dsimp [x]
  ring

/-- The even powers of the golden ratio in the rational basis `1, √5`. -/
theorem goldenRatio_pow_two_mul_fib (r : ℕ) (hr : 0 < r) :
    φ ^ (2 * r) =
      ((Nat.fib (2 * r) : ℝ) / 2 + Nat.fib (2 * r - 1)) +
        ((Nat.fib (2 * r) : ℝ) / 2) * √5 := by
  have hn : (2 * r - 1) + 1 = 2 * r := by omega
  calc
    φ ^ (2 * r) = φ ^ ((2 * r - 1) + 1) := by rw [hn]
    _ = φ * Nat.fib ((2 * r - 1) + 1) + Nat.fib (2 * r - 1) :=
      (Real.goldenRatio_mul_fib_succ_add_fib (2 * r - 1)).symm
    _ = _ := by rw [hn]; change ((1 + √5) / 2) * _ + _ = _; ring

/-- The matching even powers of the conjugate golden ratio. -/
theorem goldenConj_pow_two_mul_fib (r : ℕ) (hr : 0 < r) :
    ψ ^ (2 * r) =
      ((Nat.fib (2 * r) : ℝ) / 2 + Nat.fib (2 * r - 1)) -
        ((Nat.fib (2 * r) : ℝ) / 2) * √5 := by
  have hn : (2 * r - 1) + 1 = 2 * r := by omega
  calc
    ψ ^ (2 * r) = ψ ^ ((2 * r - 1) + 1) := by rw [hn]
    _ = ψ * Nat.fib ((2 * r - 1) + 1) + Nat.fib (2 * r - 1) :=
      (Real.goldenConj_mul_fib_succ_add_fib (2 * r - 1)).symm
    _ = _ := by rw [hn]; change ((1 - √5) / 2) * _ + _ = _; ring

/-- Every complete positive even dyadic orbit has the same irrational component
`-√5/2`; the other displayed component is rational. -/
theorem dyadic_even_value_decomposition (r : ℕ) (hr : 0 < r) :
    √5 / (φ ^ (2 * r) - 1) =
      5 * ((Nat.fib (2 * r) : ℝ) / 2) /
          (2 * ((Nat.fib (2 * r) : ℝ) / 2 + Nat.fib (2 * r - 1) - 1)) - √5 / 2 := by
  let F : ℝ := Nat.fib (2 * r)
  let G : ℝ := Nat.fib (2 * r - 1)
  let A : ℝ := F / 2 + G - 1
  let B : ℝ := F / 2
  have hp : φ ^ (2 * r) = A + 1 + B * √5 := by
    rw [goldenRatio_pow_two_mul_fib r hr]
    dsimp [A, B, F, G]
    ring
  have hc : ψ ^ (2 * r) = A + 1 - B * √5 := by
    rw [goldenConj_pow_two_mul_fib r hr]
    dsimp [A, B, F, G]
    ring
  have hprod : φ ^ (2 * r) * ψ ^ (2 * r) = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_mul]
    norm_num
  rw [hp, hc] at hprod
  have hsqrt_sq : (√5) ^ 2 = (5 : ℝ) := by norm_num
  have hnorm : A ^ 2 - 5 * B ^ 2 = -2 * A := by
    nlinarith
  have hn : 0 < 2 * r := Nat.mul_pos (by norm_num) hr
  have hnprev : 0 < 2 * r - 1 := by omega
  have hFpos : 0 < F := by
    dsimp [F]
    exact_mod_cast (Nat.fib_pos.mpr hn)
  have hGone : 1 ≤ G := by
    dsimp [G]
    exact_mod_cast (show 1 ≤ Nat.fib (2 * r - 1) by
      have := Nat.fib_pos.mpr hnprev
      omega)
  have hA : 0 < A := by dsimp [A]; linarith
  have heq : φ ^ (2 * r) - 1 = A + B * √5 := by rw [hp]; ring
  have hpgt : 1 < φ ^ (2 * r) :=
    one_lt_pow₀ Real.one_lt_goldenRatio (Nat.ne_of_gt hn)
  have hden : A + B * √5 ≠ 0 := by rw [← heq]; linarith
  have hden' : A + √5 * B ≠ 0 := by
    have he : A + √5 * B = A + B * √5 := by ring
    rwa [he]
  have habstract :
      √5 / (φ ^ (2 * r) - 1) = 5 * B / (2 * A) - √5 / 2 := by
    rw [heq]
    field_simp [hden, hden', ne_of_gt hA]
    linear_combination √5 * hnorm + A * B * hsqrt_sq
  simpa [A, B, F, G] using habstract

/-- The geometric form of the dyadic-orbit limit equals its simpler closed
form. -/
theorem dyadic_even_geometric_eq (r : ℕ) (hr : 0 < r) :
    √5 * ((φ⁻¹) ^ (2 * r) / (1 - (φ⁻¹) ^ (2 * r))) =
      √5 / (φ ^ (2 * r) - 1) := by
  let a : ℝ := φ ^ (2 * r)
  let y : ℝ := (φ⁻¹) ^ (2 * r)
  have hphi_ne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hunit : a * y = 1 := by
    dsimp [a, y]
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hphi_ne)]
  have hn : 0 < 2 * r := Nat.mul_pos (by norm_num) hr
  have ha1 : 1 < a := by
    dsimp [a]
    exact one_lt_pow₀ Real.one_lt_goldenRatio (Nat.ne_of_gt hn)
  have hinv0 : 0 ≤ φ⁻¹ := le_of_lt (inv_pos.mpr Real.goldenRatio_pos)
  have hinv1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hy1 : y < 1 := by
    dsimp [y]
    exact pow_lt_one₀ hinv0 hinv1 (Nat.ne_of_gt hn)
  have hya : 1 - y ≠ 0 := by linarith
  have hay : a - 1 ≠ 0 := by linarith
  have hfrac : y / (1 - y) = 1 / (a - 1) := by
    field_simp [hya, hay]
    nlinarith
  rw [hfrac]
  dsimp [a, y]
  ring

/-- Closed form for the reciprocal-Fibonacci series on a positive even dyadic
orbit. -/
theorem hasSum_reciprocal_fib_dyadic_even_closed (r : ℕ) (hr : 0 < r) :
    HasSum (fun j : ℕ => (Nat.fib (2 * (r * 2 ^ j)) : ℝ)⁻¹)
      (√5 / (φ ^ (2 * r) - 1)) := by
  rw [← dyadic_even_geometric_eq r hr]
  exact hasSum_reciprocal_fib_dyadic_even r hr

/-- The closed value of every complete positive even dyadic orbit is
irrational. -/
theorem irrational_dyadic_even_value (r : ℕ) (hr : 0 < r) :
    Irrational (√5 / (φ ^ (2 * r) - 1)) := by
  let q : ℚ :=
    5 * ((Nat.fib (2 * r) : ℚ) / 2) /
      (2 * ((Nat.fib (2 * r) : ℚ) / 2 + Nat.fib (2 * r - 1) - 1))
  have hsqrt : Irrational (√5) :=
    Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have hhalf : Irrational (√5 / (2 : ℚ)) :=
    hsqrt.div_ratCast (by norm_num)
  have hqsub : Irrational ((q : ℝ) - √5 / 2) := by
    simpa using hhalf.ratCast_sub q
  have hqcast :
      (q : ℝ) =
        5 * ((Nat.fib (2 * r) : ℝ) / 2) /
          (2 * ((Nat.fib (2 * r) : ℝ) / 2 + Nat.fib (2 * r - 1) - 1)) := by
    simp [q]
  rw [hqcast] at hqsub
  rw [dyadic_even_value_decomposition r hr]
  exact hqsub

/-- Every complete dyadic orbit, with an arbitrary positive starting index,
has a closed form obtained by separating its first term. -/
theorem hasSum_reciprocal_fib_complete_dyadic (m : ℕ) (hm : 0 < m) :
    HasSum (fun j : ℕ => (Nat.fib (m * 2 ^ j) : ℝ)⁻¹)
      ((Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1)) := by
  let f : ℕ → ℝ := fun j => (Nat.fib (m * 2 ^ j) : ℝ)⁻¹
  have htail := hasSum_reciprocal_fib_dyadic_even_closed m hm
  have htail' : HasSum (fun j : ℕ => f (j + 1)) (√5 / (φ ^ (2 * m) - 1)) := by
    apply htail.congr_fun
    intro j
    dsimp [f]
    congr 3
    rw [pow_succ]
    ring
  simpa [f] using htail'.zero_add

/-- The closed value of every complete dyadic orbit is irrational, irrespective
of the parity of its starting index. -/
theorem irrational_complete_dyadic_value (m : ℕ) (hm : 0 < m) :
    Irrational ((Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1)) := by
  let q : ℚ := (Nat.fib m : ℚ)⁻¹
  have htail := irrational_dyadic_even_value m hm
  have h := htail.ratCast_add q
  simpa [q] using h

/-- The `tsum` over any complete positive dyadic Fibonacci orbit is
irrational. -/
theorem irrational_tsum_reciprocal_fib_complete_dyadic (m : ℕ) (hm : 0 < m) :
    Irrational (∑' j : ℕ, (Nat.fib (m * 2 ^ j) : ℝ)⁻¹) := by
  rw [(hasSum_reciprocal_fib_complete_dyadic m hm).tsum_eq]
  exact irrational_complete_dyadic_value m hm

/-- The arbitrary-start complete dyadic orbit again has irrational component
exactly `-√5/2`. -/
theorem complete_dyadic_value_decomposition (m : ℕ) (hm : 0 < m) :
    (Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1) =
      (Nat.fib m : ℝ)⁻¹ +
        5 * ((Nat.fib (2 * m) : ℝ) / 2) /
          (2 * ((Nat.fib (2 * m) : ℝ) / 2 + Nat.fib (2 * m - 1) - 1)) - √5 / 2 := by
  rw [dyadic_even_value_decomposition m hm]
  ring

/-- No nonempty finite sum of complete positive dyadic-orbit values can be
rational.  This is the algebraic obstruction behind the failure of finite
unions of such orbits as counterexamples. -/
theorem irrational_finset_sum_complete_dyadic_values
    (s : Finset ℕ) (hs : s.Nonempty) (hpos : ∀ m ∈ s, 0 < m) :
    Irrational
      (∑ m ∈ s, ((Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1))) := by
  let p : ℕ → ℚ := fun m =>
    (Nat.fib m : ℚ)⁻¹ +
      5 * ((Nat.fib (2 * m) : ℚ) / 2) /
        (2 * ((Nat.fib (2 * m) : ℚ) / 2 + Nat.fib (2 * m - 1) - 1))
  let Q : ℚ := ∑ m ∈ s, p m
  let C : ℚ := (s.card : ℚ) / 2
  have hterm (m : ℕ) (hm : m ∈ s) :
      (Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1) = (p m : ℝ) - √5 / 2 := by
    simpa [p] using complete_dyadic_value_decomposition m (hpos m hm)
  have hsum :
      (∑ m ∈ s, ((Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1))) =
        (Q : ℝ) - (C : ℝ) * √5 := by
    calc
      _ = ∑ m ∈ s, ((p m : ℝ) - √5 / 2) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact hterm m hm
      _ = (Q : ℝ) - (C : ℝ) * √5 := by
        simp [Q, C]
        ring
  have hcard : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have hC : C ≠ 0 := by
    dsimp [C]
    exact div_ne_zero (by exact_mod_cast hcard) (by norm_num)
  have hsqrt : Irrational (√5) :=
    Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have hscaled : Irrational ((C : ℝ) * √5) := hsqrt.ratCast_mul hC
  have hirr : Irrational ((Q : ℝ) - (C : ℝ) * √5) := hscaled.ratCast_sub Q
  rw [hsum]
  exact hirr

end Research

/-!
# Scaled golden pairs with an existential common denominator
-/

namespace Research

open Real goldenRatio

/-- Membership in the two real embeddings of `ℚ(φ)`, with an unspecified
positive natural denominator. -/
def InGoldenPair (x y : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ InScaledGoldenPair q x y

/-- A scaled pair can be moved to any positive multiple denominator. -/
theorem InScaledGoldenPair.to_mul_denominator
    {q : ℕ} {x y : ℝ} (h : InScaledGoldenPair q x y)
    (r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    InScaledGoldenPair (q * r) x y := by
  obtain ⟨A, B, hx, hy⟩ := h
  refine ⟨(r : ℤ) * A, (r : ℤ) * B, ?_, ?_⟩
  · rw [hx]
    push_cast
    field_simp
  · rw [hy]
    push_cast
    field_simp

/-- Existential golden pairs are closed under subtraction. -/
theorem InGoldenPair.sub {x y x' y' : ℝ}
    (h : InGoldenPair x y) (h' : InGoldenPair x' y') :
    InGoldenPair (x - x') (y - y') := by
  obtain ⟨q, hq, hxy⟩ := h
  obtain ⟨r, hr, hxy'⟩ := h'
  refine ⟨q * r, mul_pos hq hr, ?_⟩
  exact (hxy.to_mul_denominator r hq hr).sub (mul_pos hq hr)
    (by simpa [mul_comm] using hxy'.to_mul_denominator q hr hq)

/-- Existential golden pairs are closed under addition. -/
theorem InGoldenPair.add {x y x' y' : ℝ}
    (h : InGoldenPair x y) (h' : InGoldenPair x' y') :
    InGoldenPair (x + x') (y + y') := by
  obtain ⟨q, hq, hxy⟩ := h
  obtain ⟨r, hr, hxy'⟩ := h'
  refine ⟨q * r, mul_pos hq hr, ?_⟩
  exact (hxy.to_mul_denominator r hq hr).add (mul_pos hq hr)
    (by simpa [mul_comm] using hxy'.to_mul_denominator q hr hq)

/-- A rational number has the same value under both embeddings. -/
theorem rational_mem_goldenPair (p : ℚ) :
    InGoldenPair (p : ℝ) (p : ℝ) := by
  refine ⟨p.den, p.den_pos, p.num, 0, ?_, ?_⟩
  · simp only [Int.cast_zero, zero_mul, add_zero]
    rw [Rat.cast_def]
  · simp only [Int.cast_zero, zero_mul, add_zero]
    rw [Rat.cast_def]

/-- A rational divided by `√5` has opposite values under the two embeddings. -/
theorem rational_inv_sqrtFive_mem_goldenPair (p : ℚ) :
    InGoldenPair ((√5)⁻¹ * (p : ℝ)) (-((√5)⁻¹ * (p : ℝ))) := by
  refine ⟨5 * p.den, by positivity, ?_⟩
  have h := rational_inv_sqrtFive_mem_pair p.num p.den p.den_pos
  simpa only [Rat.cast_def] using h

/-- The rational part in the decomposition of one complete dyadic orbit. -/
def completeDyadicRationalPart (m : ℕ) : ℚ :=
  (Nat.fib m : ℚ)⁻¹ +
    5 * ((Nat.fib (2 * m) : ℚ) / 2) /
      (2 * ((Nat.fib (2 * m) : ℚ) / 2 + Nat.fib (2 * m - 1) - 1))

/-- Chosen conjugate of the normalized value of one complete dyadic orbit. -/
noncomputable def completeDyadicNormalizedConjugate (m : ℕ) : ℝ :=
  -((√5)⁻¹ * (completeDyadicRationalPart m : ℝ)) - 1 / 2

/-- The normalized complete-dyadic value and its chosen conjugate lie in
`ℚ(φ)` with one positive common denominator. -/
theorem complete_dyadic_normalized_mem_goldenPair
    (m : ℕ) (hm : 0 < m) :
    InGoldenPair
      ((√5)⁻¹ * (∑' s : ℕ, (Nat.fib (m * 2 ^ s) : ℝ)⁻¹))
      (completeDyadicNormalizedConjugate m) := by
  have hp := rational_inv_sqrtFive_mem_goldenPair
    (completeDyadicRationalPart m)
  have hh := rational_mem_goldenPair (-(1 : ℚ) / 2)
  have hadd := hp.add hh
  have hsum := (hasSum_reciprocal_fib_complete_dyadic m hm).tsum_eq
  have hdecomp :
      (Nat.fib m : ℝ)⁻¹ + √5 / (φ ^ (2 * m) - 1) =
        (completeDyadicRationalPart m : ℝ) - √5 / 2 := by
    simpa [completeDyadicRationalPart] using
      complete_dyadic_value_decomposition m hm
  rw [hsum, hdecomp]
  dsimp only [completeDyadicNormalizedConjugate]
  have hs : √(5 : ℝ) ≠ 0 := by positivity
  convert hadd using 1
  · norm_num
    field_simp
    ring
  · norm_num
    ring

/-- Deleting one embedded complete dyadic tail from a quadratic total leaves
the infinite complement with another quadratic total pair. -/
theorem delete_complete_dyadic_tail_mem_goldenPair
    (n k : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite)
    (m : ℕ) (hm : 0 < m) (hk : StrictMono k)
    (htail : ∀ s, n (k s) = m * 2 ^ s)
    (Tconj : ℝ)
    (horig : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj) :
    InGoldenPair
      ((√5)⁻¹ * (∑' t : ℕ,
        (Nat.fib (deletePositionSubsequence n k t) : ℝ)⁻¹))
      (Tconj - completeDyadicNormalizedConjugate m) := by
  let f : ℕ → ℝ := fun i => (Nat.fib (n i) : ℝ)⁻¹
  have hf : Summable f := by
    simpa [f] using (summable_and_tsum_shift_le n hpos hmono 0).1
  have hsplit := tsum_range_add_tsum_complement f hf k hk hinf
  have htailTsum : (∑' s : ℕ, f (k s)) =
      ∑' s : ℕ, (Nat.fib (m * 2 ^ s) : ℝ)⁻¹ := by
    apply tsum_congr
    intro s
    simp only [f, htail s]
  have hpairTail := complete_dyadic_normalized_mem_goldenPair m hm
  have hsub := horig.sub hpairTail
  convert hsub using 1
  dsimp [deletePositionSubsequence, f] at hsplit ⊢
  dsimp [f] at htailTsum
  rw [← htailTsum]
  linear_combination (√5)⁻¹ * hsplit

end Research

/-!
# Iterating complete-tail extraction through an infinite complement
-/

namespace Research

open Real goldenRatio

/-- If the infinite complement after deleting one complete tail still has
unbounded two-adic order, the quadratic-pair argument extracts a second,
disjoint complete tail in the original sequence. -/
theorem exists_disjoint_complete_tail_in_unbounded_complement
    (n k : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (m : ℕ) (hm : 0 < m) (hk : StrictMono k)
    (htail : ∀ s, n (k s) = m * 2 ^ s)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite)
    (Tconj : ℝ)
    (horig : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj)
    (hunb : UnboundedTwoAdicOrder (deletePositionSubsequence n k)) :
    ∃ m' : ℕ, 0 < m' ∧ ∃ l : ℕ → ℕ, StrictMono l ∧
      (∀ s, n (l s) = m' * 2 ^ s) ∧
      (∀ s, l s ∉ Set.range k) := by
  let n' := deletePositionSubsequence n k
  have hnData := deletePositionSubsequence_pos_strictMono
    n k hpos hmono hinf
  have hratio' := deletePositionSubsequence_ratioGap
    n k hmono hinf c hratio
  have hpairComp := delete_complete_dyadic_tail_mem_goldenPair
    n k hpos hmono hinf m hm hk htail Tconj horig
  obtain ⟨qden, hqden, htotal⟩ := hpairComp
  let T' : ℝ := (√5)⁻¹ *
    (∑' t : ℕ, (Nat.fib (n' t) : ℝ)⁻¹)
  let Tconj' : ℝ := Tconj - completeDyadicNormalizedConjugate m
  have hsum : HasSum (fun z : ℕ =>
      (selectedFibLambertCoeff n' z : ℝ) * (φ⁻¹) ^ z) T' := by
    exact hasSum_selectedFibLambertCoeff n' hnData.1 hnData.2
  have htotal' : InScaledGoldenPair qden T' Tconj' := by
    simpa [T', Tconj', n'] using htotal
  obtain ⟨m', hm', k', hk', htail'⟩ :=
    exists_complete_selected_dyadic_tail_of_pair_of_unboundedOrder
      n' hnData.1 hnData.2 c hc hratio' qden hqden T' Tconj'
        hsum htotal' q hqpos hq hunb
  let l : ℕ → ℕ := fun s => complementPositionSequence k (k' s)
  have hlmono : StrictMono l :=
    (complementPositionSequence_strictMono k hinf).comp hk'
  refine ⟨m', hm', l, hlmono, ?_, ?_⟩
  · intro s
    simpa [l, n', deletePositionSubsequence] using htail' s
  · intro s
    exact complementPositionSequence_not_mem_range k hinf (k' s)

end Research

/-!
# Packing selected positions inside one multiplicative doubling window
-/

namespace Research

/-- If `c^q≥2`, at most `q` selected values can lie in any half-open window
`[M,2M)`. -/
theorem card_positions_in_doubling_window_le
    (n : ℕ → ℕ) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (M : ℕ) (hM : 0 < M) (J : Finset ℕ)
    (hJ : ∀ i ∈ J, M ≤ n i ∧ n i < 2 * M) :
    J.card ≤ q := by
  by_contra hcard
  have hqcard : q < J.card := by omega
  have hJne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he] at hqcard
    simp at hqcard
  let lo := J.min' hJne
  let hi := J.max' hJne
  have hloMem : lo ∈ J := Finset.min'_mem J hJne
  have hhiMem : hi ∈ J := Finset.max'_mem J hJne
  have hsubset : J ⊆ Finset.Icc lo hi := by
    intro i hiJ
    exact Finset.mem_Icc.mpr
      ⟨Finset.min'_le J i hiJ, Finset.le_max' J i hiJ⟩
  have hcardInterval := Finset.card_le_card hsubset
  have hqspan : lo + q ≤ hi := by
    have hlohi : lo ≤ hi := Finset.min'_le J hi hhiMem
    rw [Nat.card_Icc] at hcardInterval
    omega
  have hgrowth := ratio_gap_geometric_growth_from
    n c (le_trans (by norm_num : (0 : ℝ) ≤ 1) hc.le) hratio lo q
  have hnmono : n (lo + q) ≤ n hi := hmono.monotone hqspan
  have hnmonoR : (n (lo + q) : ℝ) ≤ n hi := by exact_mod_cast hnmono
  have hloWindow := (hJ lo hloMem).1
  have hhiWindow := (hJ hi hhiMem).2
  have hloWindowR : (M : ℝ) ≤ n lo := by exact_mod_cast hloWindow
  have hhiWindowR : (n hi : ℝ) < 2 * M := by exact_mod_cast hhiWindow
  have hcq0 : 0 ≤ c ^ q := pow_nonneg (le_trans (by norm_num) hc.le) _
  have hchain : (2 : ℝ) * M ≤ c ^ q * n lo := by
    calc
      (2 : ℝ) * M ≤ c ^ q * M := by gcongr
      _ ≤ c ^ q * n lo := by gcongr
  linarith [hchain, hgrowth, hnmonoR, hhiWindowR]

end Research


/-!
# Packing pairwise-disjoint complete dyadic tails
-/

namespace Research

/-- Every positive dyadic ray whose root is at most `M` has a unique first
point in the half-open doubling window `[M,2M)`.  Only existence is needed
here. -/
theorem exists_dyadic_ray_point_in_window
    (m M : ℕ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ s : ℕ, M ≤ m * 2 ^ s ∧ m * 2 ^ s < 2 * M := by
  have hex : ∃ s : ℕ, M ≤ m * 2 ^ s := by
    obtain ⟨s, hs⟩ :=
      pow_unbounded_of_one_lt M (by norm_num : (1 : ℕ) < 2)
    refine ⟨s, ?_⟩
    have hpow : 2 ^ s ≤ m * 2 ^ s := by
      simpa using Nat.mul_le_mul_right (2 ^ s) hm
    exact hs.le.trans hpow
  let s := Nat.find hex
  have hsLower : M ≤ m * 2 ^ s := Nat.find_spec hex
  refine ⟨s, hsLower, ?_⟩
  rcases hsval : Nat.find hex with _ | t
  · have hs0 : s = 0 := by simpa [s] using hsval
    simp only [hs0, pow_zero, mul_one] at hsLower ⊢
    omega
  · have hsSucc : s = t + 1 := by simpa [s] using hsval
    have htlt : t < Nat.find hex := by rw [hsval]; omega
    have hprev : ¬ M ≤ m * 2 ^ t := Nat.find_min hex htlt
    have hprev' : m * 2 ^ t < M := Nat.lt_of_not_ge hprev
    rw [hsSucc, pow_succ]
    calc
      m * (2 ^ t * 2) = 2 * (m * 2 ^ t) := by ring
      _ < 2 * M := Nat.mul_lt_mul_of_pos_left hprev' (by omega)

/-- A ratio-gap sequence contains at most `q` pairwise position-disjoint
embedded complete dyadic tails when `c^q ≥ 2`. -/
theorem card_pairwise_disjoint_complete_dyadic_tails_le
    {ι : Type*} [Fintype ι]
    (n : ℕ → ℕ) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (m : ι → ℕ) (hm : ∀ a, 0 < m a)
    (k : ι → ℕ → ℕ)
    (htail : ∀ a s, n (k a s) = m a * 2 ^ s)
    (hdisj : Pairwise fun a b =>
      Disjoint (Set.range (k a)) (Set.range (k b))) :
    Fintype.card ι ≤ q := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
      letI := hempty
      simp
  | inr hnonempty =>
      letI := hnonempty
      let M : ℕ := ∑ a : ι, m a
      have hM : 0 < M := by
        dsimp [M]
        exact Finset.sum_pos (fun a _ => hm a) Finset.univ_nonempty
      have hroot_le : ∀ a : ι, m a ≤ M := by
        intro a
        dsimp [M]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      have hscale : ∀ a : ι, ∃ s : ℕ,
          M ≤ m a * 2 ^ s ∧ m a * 2 ^ s < 2 * M := by
        intro a
        exact exists_dyadic_ray_point_in_window (m a) M (hm a) (hroot_le a)
      choose s hs using hscale
      let pos : ι → ℕ := fun a => k a (s a)
      have hposinj : Function.Injective pos := by
        intro a b hab
        by_contra hne
        have hd := hdisj hne
        change Disjoint (Set.range (k a)) (Set.range (k b)) at hd
        change k a (s a) = k b (s b) at hab
        have ha : k a (s a) ∈ Set.range (k a) := ⟨s a, rfl⟩
        have hb : k a (s a) ∈ Set.range (k b) := ⟨s b, hab.symm⟩
        exact (Set.disjoint_left.mp hd ha) hb
      let J : Finset ℕ := Finset.univ.image pos
      have hcardJ : J.card = Fintype.card ι := by
        dsimp [J]
        rw [Finset.card_image_iff.mpr hposinj.injOn]
        simp
      have hJ : ∀ i ∈ J, M ≤ n i ∧ n i < 2 * M := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨a, -, rfl⟩ := hi
        dsimp [pos]
        rw [htail]
        exact hs a
      have hpack := card_positions_in_doubling_window_le
        n hmono c hc hratio q hq M hM J hJ
      omega

end Research


/-!
# Finite iteration of complete-dyadic-tail deletion
-/

namespace Research

open Real goldenRatio

/-- One complete dyadic tail embedded in the positions of the original
sequence. -/
structure EmbeddedCompleteDyadicTail (n : ℕ → ℕ) where
  root : ℕ
  root_pos : 0 < root
  positions : ℕ → ℕ
  positions_strictMono : StrictMono positions
  values : ∀ s, n (positions s) = root * 2 ^ s

/-- A state obtained after deleting finitely many pairwise-disjoint complete
 tails.  `remainingPositions` embeds the still-infinite remainder back into the
 original sequence. -/
structure DyadicDeletionConfig (n : ℕ → ℕ) where
  remainingPositions : ℕ → ℕ
  remaining_strictMono : StrictMono remainingPositions
  tails : List (EmbeddedCompleteDyadicTail n)
  tails_pairwise : tails.Pairwise fun A B =>
    Disjoint (Set.range A.positions) (Set.range B.positions)
  remaining_avoids : ∀ t A, A ∈ tails →
    remainingPositions t ∉ Set.range A.positions
  conjugate : ℝ
  total_pair : InGoldenPair
    ((√5)⁻¹ * (∑' t : ℕ,
      (Nat.fib (n (remainingPositions t)) : ℝ)⁻¹)) conjugate

/-- The sequence represented by the infinite remainder of a deletion state. -/
def DyadicDeletionConfig.sequence {n : ℕ → ℕ}
    (cfg : DyadicDeletionConfig n) : ℕ → ℕ :=
  fun t => n (cfg.remainingPositions t)

lemma DyadicDeletionConfig.sequence_pos
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hpos : ∀ i, 0 < n i) :
    ∀ t, 0 < cfg.sequence t := by
  intro t
  exact hpos _

lemma DyadicDeletionConfig.sequence_strictMono
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hmono : StrictMono n) :
    StrictMono cfg.sequence := by
  exact hmono.comp cfg.remaining_strictMono

lemma DyadicDeletionConfig.sequence_ratioGap
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hmono : StrictMono n) (c : ℝ)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1)) :
    ∀ t, c * (cfg.sequence t : ℝ) ≤ cfg.sequence (t + 1) := by
  intro t
  have he : cfg.remainingPositions t + 1 ≤
      cfg.remainingPositions (t + 1) :=
    cfg.remaining_strictMono (Nat.lt_succ_self t)
  have hnle : n (cfg.remainingPositions t + 1) ≤
      n (cfg.remainingPositions (t + 1)) := hmono.monotone he
  have hnleR : (n (cfg.remainingPositions t + 1) : ℝ) ≤
      n (cfg.remainingPositions (t + 1)) := by exact_mod_cast hnle
  exact (hratio (cfg.remainingPositions t)).trans hnleR

/-- The initial state has deleted no tails. -/
def initialDyadicDeletionConfig
    (n : ℕ → ℕ) (Tconj : ℝ)
    (htotal : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj) :
    DyadicDeletionConfig n where
  remainingPositions := id
  remaining_strictMono := strictMono_id
  tails := []
  tails_pairwise := by simp
  remaining_avoids := by simp
  conjugate := Tconj
  total_pair := by simpa

/-- A state is terminal if its infinite remainder has bounded two-adic order,
or if one final complete tail leaves only finitely many positions. -/
def DyadicDeletionConfig.Terminal {n : ℕ → ℕ}
    (cfg : DyadicDeletionConfig n) : Prop :=
  ¬ UnboundedTwoAdicOrder cfg.sequence ∨
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ s, cfg.sequence (k s) = m * 2 ^ s) ∧
      {i : ℕ | i ∉ Set.range k}.Finite

/-- The finite list stored in any deletion state obeys the global packing
bound. -/
theorem DyadicDeletionConfig.tails_length_le
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q) :
    cfg.tails.length ≤ q := by
  classical
  let getTail : Fin cfg.tails.length → EmbeddedCompleteDyadicTail n :=
    fun a => cfg.tails.get a
  have hdisj : Pairwise fun a b : Fin cfg.tails.length =>
      Disjoint (Set.range (getTail a).positions)
        (Set.range (getTail b).positions) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hablt | hbalt
    · exact (List.pairwise_iff_get.mp cfg.tails_pairwise) a b hablt
    · exact ((List.pairwise_iff_get.mp cfg.tails_pairwise) b a hbalt).symm
  have hpack := card_pairwise_disjoint_complete_dyadic_tails_le
    n hmono c hc hratio q hq
    (fun a => (getTail a).root)
    (fun a => (getTail a).root_pos)
    (fun a => (getTail a).positions)
    (fun a s => (getTail a).values s) hdisj
  simpa using hpack

/-- From a nonterminal state with unbounded order, either the extracted tail
leaves a finite remainder (so the state is terminal), or deleting it produces
another valid state with one more stored tail. -/
theorem DyadicDeletionConfig.terminal_or_extend
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    cfg.Terminal ∨
      ∃ cfg' : DyadicDeletionConfig n,
        cfg'.tails.length = cfg.tails.length + 1 := by
  classical
  by_cases hunb : UnboundedTwoAdicOrder cfg.sequence
  · have hposCur := cfg.sequence_pos hpos
    have hmonoCur := cfg.sequence_strictMono hmono
    have hratioCur := cfg.sequence_ratioGap hmono c hratio
    obtain ⟨qden, hqden, hpair⟩ := cfg.total_pair
    have hsum := hasSum_selectedFibLambertCoeff cfg.sequence hposCur hmonoCur
    obtain ⟨m, hm, k, hk, htail⟩ :=
      exists_complete_selected_dyadic_tail_of_pair_of_unboundedOrder
        cfg.sequence hposCur hmonoCur c hc hratioCur
        qden hqden
        ((√5)⁻¹ * (∑' t : ℕ,
          (Nat.fib (cfg.sequence t) : ℝ)⁻¹)) cfg.conjugate
        hsum (by simpa [DyadicDeletionConfig.sequence] using hpair)
        q hqpos hq hunb
    by_cases hinf : {i : ℕ | i ∉ Set.range k}.Infinite
    · let newTail : EmbeddedCompleteDyadicTail n :=
        { root := m
          root_pos := hm
          positions := cfg.remainingPositions ∘ k
          positions_strictMono := cfg.remaining_strictMono.comp hk
          values := by
            intro s
            simpa [DyadicDeletionConfig.sequence, Function.comp_def] using htail s }
      let newRemaining : ℕ → ℕ :=
        cfg.remainingPositions ∘ complementPositionSequence k
      have hnewRemainingMono : StrictMono newRemaining :=
        cfg.remaining_strictMono.comp
          (complementPositionSequence_strictMono k hinf)
      have hnewPair := delete_complete_dyadic_tail_mem_goldenPair
        cfg.sequence k hposCur hmonoCur hinf m hm hk htail
          cfg.conjugate
          (by simpa [DyadicDeletionConfig.sequence] using cfg.total_pair)
      have hnewPair' : InGoldenPair
          ((√5)⁻¹ * (∑' t : ℕ,
            (Nat.fib (n (newRemaining t)) : ℝ)⁻¹))
          (cfg.conjugate - completeDyadicNormalizedConjugate m) := by
        simpa [newRemaining, deletePositionSubsequence,
          DyadicDeletionConfig.sequence, Function.comp_def] using hnewPair
      let cfg' : DyadicDeletionConfig n :=
        { remainingPositions := newRemaining
          remaining_strictMono := hnewRemainingMono
          tails := newTail :: cfg.tails
          tails_pairwise := by
            rw [List.pairwise_cons]
            refine ⟨?_, cfg.tails_pairwise⟩
            intro A hA
            rw [Set.disjoint_left]
            intro x hx
            rcases hx with ⟨s, rfl⟩
            exact cfg.remaining_avoids (k s) A hA
          remaining_avoids := by
            intro t A hA
            rw [List.mem_cons] at hA
            rcases hA with rfl | hA
            · intro hmem
              rcases hmem with ⟨s, hs⟩
              have heq : k s = complementPositionSequence k t :=
                cfg.remaining_strictMono.injective (by
                  simpa [newTail, newRemaining, Function.comp_def] using hs)
              exact (complementPositionSequence_not_mem_range k hinf t)
                ⟨s, heq⟩
            · exact cfg.remaining_avoids
                (complementPositionSequence k t) A hA
          conjugate := cfg.conjugate - completeDyadicNormalizedConjugate m
          total_pair := hnewPair' }
      right
      refine ⟨cfg', ?_⟩
      simp [cfg']
    · left
      right
      exact ⟨m, hm, k, hk, htail, Set.not_infinite.mp hinf⟩
  · left
    exact Or.inl hunb

/-- Finite iteration must terminate: after deleting at most the packing-bound
number of pairwise-disjoint complete tails, the remaining sequence either has
bounded two-adic order, or consists of one final complete tail plus finitely
many exceptional positions. -/
theorem exists_terminal_dyadic_deletion_config
    (n : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (Tconj : ℝ)
    (htotal : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj) :
    ∃ cfg : DyadicDeletionConfig n, cfg.Terminal := by
  classical
  let initialConfig := initialDyadicDeletionConfig n Tconj htotal
  by_contra hterminal
  have hnot : ∀ cfg : DyadicDeletionConfig n, ¬ cfg.Terminal := by
    simpa only [not_exists] using hterminal
  have hstep : ∀ cfg : DyadicDeletionConfig n,
      ∃ cfg' : DyadicDeletionConfig n,
        cfg'.tails.length = cfg.tails.length + 1 := by
    intro cfg
    rcases cfg.terminal_or_extend hpos hmono c hc hratio q hqpos hq with
      hterm | hext
    · exact False.elim (hnot cfg hterm)
    · exact hext
  let next : DyadicDeletionConfig n → DyadicDeletionConfig n :=
    fun cfg => Classical.choose (hstep cfg)
  have hnext : ∀ cfg : DyadicDeletionConfig n,
      (next cfg).tails.length = cfg.tails.length + 1 := by
    intro cfg
    exact Classical.choose_spec (hstep cfg)
  let cfgAt : ℕ → DyadicDeletionConfig n :=
    fun r => (next^[r]) initialConfig
  have hlength : ∀ r, (cfgAt r).tails.length = r := by
    intro r
    induction r with
    | zero => simp [cfgAt, initialConfig, initialDyadicDeletionConfig]
    | succ r ihr =>
        rw [show cfgAt (r + 1) = next (cfgAt r) by
          simp [cfgAt, Function.iterate_succ_apply']]
        rw [hnext, ihr]
  have hbound := (cfgAt (q + 1)).tails_length_le
    hmono c hc hratio q hq
  rw [hlength (q + 1)] at hbound
  omega

end Research


/-!
# Tail-deletion configurations which exactly cover the original positions
-/

namespace Research

open Real goldenRatio

/-- The remaining positions together with all stored deleted tails cover every
position of the original sequence.  Disjointness is already part of
`DyadicDeletionConfig`. -/
def DyadicDeletionConfig.CoversOriginal
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n) : Prop :=
  ∀ i : ℕ,
    i ∈ Set.range cfg.remainingPositions ∨
      ∃ A ∈ cfg.tails, i ∈ Set.range A.positions

lemma initialDyadicDeletionConfig_coversOriginal
    (n : ℕ → ℕ) (Tconj : ℝ)
    (htotal : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj) :
    (initialDyadicDeletionConfig n Tconj htotal).CoversOriginal := by
  intro i
  left
  exact ⟨i, rfl⟩

/-- Delete one specified complete tail from a covered configuration whose
complement is infinite.  The resulting state remains covered and has one more
stored tail. -/
theorem DyadicDeletionConfig.extend_by_complete_tail
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hcovers : cfg.CoversOriginal)
    (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (m : ℕ) (hm : 0 < m) (k : ℕ → ℕ) (hk : StrictMono k)
    (htail : ∀ s, cfg.sequence (k s) = m * 2 ^ s)
    (hinf : {i : ℕ | i ∉ Set.range k}.Infinite) :
    ∃ cfg' : DyadicDeletionConfig n,
      cfg'.tails.length = cfg.tails.length + 1 ∧
      cfg'.CoversOriginal := by
  classical
  have hposCur := cfg.sequence_pos hpos
  have hmonoCur := cfg.sequence_strictMono hmono
  let newTail : EmbeddedCompleteDyadicTail n :=
    { root := m
      root_pos := hm
      positions := cfg.remainingPositions ∘ k
      positions_strictMono := cfg.remaining_strictMono.comp hk
      values := by
        intro s
        simpa [DyadicDeletionConfig.sequence, Function.comp_def] using htail s }
  let newRemaining : ℕ → ℕ :=
    cfg.remainingPositions ∘ complementPositionSequence k
  have hnewRemainingMono : StrictMono newRemaining :=
    cfg.remaining_strictMono.comp
      (complementPositionSequence_strictMono k hinf)
  have hnewPair := delete_complete_dyadic_tail_mem_goldenPair
    cfg.sequence k hposCur hmonoCur hinf m hm hk htail
      cfg.conjugate
      (by simpa [DyadicDeletionConfig.sequence] using cfg.total_pair)
  have hnewPair' : InGoldenPair
      ((√5)⁻¹ * (∑' t : ℕ,
        (Nat.fib (n (newRemaining t)) : ℝ)⁻¹))
      (cfg.conjugate - completeDyadicNormalizedConjugate m) := by
    simpa [newRemaining, deletePositionSubsequence,
      DyadicDeletionConfig.sequence, Function.comp_def] using hnewPair
  let cfg' : DyadicDeletionConfig n :=
    { remainingPositions := newRemaining
      remaining_strictMono := hnewRemainingMono
      tails := newTail :: cfg.tails
      tails_pairwise := by
        rw [List.pairwise_cons]
        refine ⟨?_, cfg.tails_pairwise⟩
        intro A hA
        rw [Set.disjoint_left]
        intro x hx
        rcases hx with ⟨s, rfl⟩
        exact cfg.remaining_avoids (k s) A hA
      remaining_avoids := by
        intro t A hA
        rw [List.mem_cons] at hA
        rcases hA with rfl | hA
        · intro hmem
          rcases hmem with ⟨s, hs⟩
          have heq : k s = complementPositionSequence k t :=
            cfg.remaining_strictMono.injective (by
              simpa [newTail, newRemaining, Function.comp_def] using hs)
          exact (complementPositionSequence_not_mem_range k hinf t)
            ⟨s, heq⟩
        · exact cfg.remaining_avoids
            (complementPositionSequence k t) A hA
      conjugate := cfg.conjugate - completeDyadicNormalizedConjugate m
      total_pair := hnewPair' }
  refine ⟨cfg', by simp [cfg'], ?_⟩
  intro i
  rcases hcovers i with hi | ⟨A, hA, hiA⟩
  · rcases hi with ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range k
    · right
      refine ⟨newTail, by simp [cfg'], ?_⟩
      rcases hj with ⟨s, rfl⟩
      exact ⟨s, by simp [newTail]⟩
    · left
      have hj' : j ∈ Set.range (complementPositionSequence k) := by
        rw [range_complementPositionSequence k hinf]
        exact hj
      rcases hj' with ⟨t, rfl⟩
      exact ⟨t, by simp [cfg', newRemaining, Function.comp_def]⟩
  · right
    exact ⟨A, by simp [cfg', hA], hiA⟩

/-- The covered version of the one-step alternative. -/
theorem DyadicDeletionConfig.covered_terminal_or_extend
    {n : ℕ → ℕ} (cfg : DyadicDeletionConfig n)
    (hcovers : cfg.CoversOriginal)
    (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    cfg.Terminal ∨
      ∃ cfg' : DyadicDeletionConfig n,
        cfg'.tails.length = cfg.tails.length + 1 ∧
        cfg'.CoversOriginal := by
  classical
  by_cases hunb : UnboundedTwoAdicOrder cfg.sequence
  · have hposCur := cfg.sequence_pos hpos
    have hmonoCur := cfg.sequence_strictMono hmono
    have hratioCur := cfg.sequence_ratioGap hmono c hratio
    obtain ⟨qden, hqden, hpair⟩ := cfg.total_pair
    have hsum := hasSum_selectedFibLambertCoeff cfg.sequence hposCur hmonoCur
    obtain ⟨m, hm, k, hk, htail⟩ :=
      exists_complete_selected_dyadic_tail_of_pair_of_unboundedOrder
        cfg.sequence hposCur hmonoCur c hc hratioCur
        qden hqden
        ((√5)⁻¹ * (∑' t : ℕ,
          (Nat.fib (cfg.sequence t) : ℝ)⁻¹)) cfg.conjugate
        hsum (by simpa [DyadicDeletionConfig.sequence] using hpair)
        q hqpos hq hunb
    by_cases hinf : {i : ℕ | i ∉ Set.range k}.Infinite
    · right
      exact cfg.extend_by_complete_tail hcovers hpos hmono
        m hm k hk htail hinf
    · left
      right
      exact ⟨m, hm, k, hk, htail, Set.not_infinite.mp hinf⟩
  · left
    exact Or.inl hunb

/-- The finite deletion process can be chosen to preserve exact coverage of
all original positions. -/
theorem exists_covered_terminal_dyadic_deletion_config
    (n : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (Tconj : ℝ)
    (htotal : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹)) Tconj) :
    ∃ cfg : DyadicDeletionConfig n,
      cfg.Terminal ∧ cfg.CoversOriginal := by
  classical
  let initialConfig := initialDyadicDeletionConfig n Tconj htotal
  have hinitCover : initialConfig.CoversOriginal := by
    exact initialDyadicDeletionConfig_coversOriginal n Tconj htotal
  by_contra hterminal
  have hnot : ∀ cfg : DyadicDeletionConfig n,
      cfg.CoversOriginal → ¬ cfg.Terminal := by
    intro cfg hcov hterm
    exact hterminal ⟨cfg, hterm, hcov⟩
  have hstep : ∀ cfg : DyadicDeletionConfig n,
      cfg.CoversOriginal →
      ∃ cfg' : DyadicDeletionConfig n,
        cfg'.tails.length = cfg.tails.length + 1 ∧
        cfg'.CoversOriginal := by
    intro cfg hcov
    rcases cfg.covered_terminal_or_extend hcov hpos hmono
      c hc hratio q hqpos hq with hterm | hext
    · exact False.elim (hnot cfg hcov hterm)
    · exact hext
  let next : DyadicDeletionConfig n → DyadicDeletionConfig n :=
    fun cfg => if hcov : cfg.CoversOriginal then
      Classical.choose (hstep cfg hcov) else cfg
  have hnext : ∀ cfg : DyadicDeletionConfig n,
      ∀ hcov : cfg.CoversOriginal,
        (next cfg).tails.length = cfg.tails.length + 1 ∧
        (next cfg).CoversOriginal := by
    intro cfg hcov
    rw [show next cfg = Classical.choose (hstep cfg hcov) by
      simp [next, hcov]]
    exact Classical.choose_spec (hstep cfg hcov)
  let cfgAt : ℕ → DyadicDeletionConfig n :=
    fun r => (next^[r]) initialConfig
  have hdata : ∀ r,
      (cfgAt r).tails.length = r ∧ (cfgAt r).CoversOriginal := by
    intro r
    induction r with
    | zero =>
        exact ⟨by simp [cfgAt, initialConfig, initialDyadicDeletionConfig], hinitCover⟩
    | succ r ihr =>
        have heq : cfgAt (r + 1) = next (cfgAt r) := by
          simp [cfgAt, Function.iterate_succ_apply']
        rw [heq]
        have hn := hnext (cfgAt r) ihr.2
        constructor
        · rw [hn.1, ihr.1]
        · exact hn.2
  have hbound := (cfgAt (q + 1)).tails_length_le
    hmono c hc hratio q hq
  rw [(hdata (q + 1)).1] at hbound
  omega

end Research


/-!
# Irrationality of the finite-remainder terminal branch
-/

namespace Research


open Real goldenRatio

/-- If a covered deletion configuration has one final complete tail with only
finitely many remaining exceptional positions, then the original reciprocal-
Fibonacci sum is irrational. -/
theorem irrational_of_covered_config_finite_remainder
    (n : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (cfg : DyadicDeletionConfig n) (hcovers : cfg.CoversOriginal)
    (m : ℕ) (hm : 0 < m) (k : ℕ → ℕ) (hk : StrictMono k)
    (htail : ∀ s, cfg.sequence (k s) = m * 2 ^ s)
    (hfinite : {i : ℕ | i ∉ Set.range k}.Finite) :
    Irrational (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹) := by
  classical
  let C : Set ℕ := {i : ℕ | i ∉ Set.range k}
  letI : Fintype C := hfinite.fintype
  let getTail : Fin cfg.tails.length → EmbeddedCompleteDyadicTail n :=
    fun a => cfg.tails.get a
  let f : ℕ → ℝ := fun i => (Nat.fib (n i) : ℝ)⁻¹
  let X := (C ⊕ ℕ) ⊕ (Fin cfg.tails.length × ℕ)
  let positionMap : X → ℕ
    | Sum.inl (Sum.inl j) => cfg.remainingPositions j
    | Sum.inl (Sum.inr s) => cfg.remainingPositions (k s)
    | Sum.inr p => (getTail p.1).positions p.2
  have hstoredDisjoint : ∀ a b : Fin cfg.tails.length, a ≠ b →
      Disjoint (Set.range (getTail a).positions)
        (Set.range (getTail b).positions) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hablt | hbalt
    · exact (List.pairwise_iff_get.mp cfg.tails_pairwise) a b hablt
    · exact ((List.pairwise_iff_get.mp cfg.tails_pairwise) b a hbalt).symm
  have hmapInj : Function.Injective positionMap := by
    intro x y hxy
    rcases x with xL | xS
    · rcases xL with xE | xF
      · rcases y with yL | yS
        · rcases yL with yE | yF
          · apply congrArg Sum.inl
            apply congrArg Sum.inl
            apply Subtype.ext
            exact cfg.remaining_strictMono.injective hxy
          · exfalso
            have heq : (xE : ℕ) = k yF :=
              cfg.remaining_strictMono.injective hxy
            exact xE.property ⟨yF, heq.symm⟩
        · exfalso
          exact (cfg.remaining_avoids xE (getTail yS.1)
            (List.get_mem cfg.tails yS.1)) ⟨yS.2, hxy.symm⟩
      · rcases y with yL | yS
        · rcases yL with yE | yF
          · exfalso
            have heq : k xF = (yE : ℕ) :=
              cfg.remaining_strictMono.injective hxy
            exact yE.property ⟨xF, heq⟩
          · apply congrArg Sum.inl
            apply congrArg Sum.inr
            exact hk.injective (cfg.remaining_strictMono.injective hxy)
        · exfalso
          exact (cfg.remaining_avoids (k xF) (getTail yS.1)
            (List.get_mem cfg.tails yS.1)) ⟨yS.2, hxy.symm⟩
    · rcases y with yL | yS
      · rcases yL with yE | yF
        · exfalso
          exact (cfg.remaining_avoids yE (getTail xS.1)
            (List.get_mem cfg.tails xS.1)) ⟨xS.2, hxy⟩
        · exfalso
          exact (cfg.remaining_avoids (k yF) (getTail xS.1)
            (List.get_mem cfg.tails xS.1)) ⟨xS.2, hxy⟩
      · rcases xS with ⟨a, s⟩
        rcases yS with ⟨b, t⟩
        by_cases hab : a = b
        · subst b
          have hst : s = t := (getTail a).positions_strictMono.injective hxy
          subst t
          rfl
        · exfalso
          have hd := hstoredDisjoint a b hab
          exact (Set.disjoint_left.mp hd
            (show (getTail a).positions s ∈ Set.range (getTail a).positions
              from ⟨s, rfl⟩)) ⟨t, hxy.symm⟩
  have hmapSurj : Function.Surjective positionMap := by
    intro i
    rcases hcovers i with hi | ⟨A, hA, hiA⟩
    · rcases hi with ⟨j, rfl⟩
      by_cases hj : j ∈ Set.range k
      · rcases hj with ⟨s, rfl⟩
        exact ⟨Sum.inl (Sum.inr s), rfl⟩
      · let jC : C := ⟨j, hj⟩
        exact ⟨Sum.inl (Sum.inl jC), rfl⟩
    · obtain ⟨a, ha⟩ := List.get_of_mem hA
      rcases hiA with ⟨s, hs⟩
      refine ⟨Sum.inr (a, s), ?_⟩
      change (getTail a).positions s = i
      rw [show getTail a = A by simpa [getTail] using ha]
      exact hs
  let e : X ≃ ℕ := Equiv.ofBijective positionMap ⟨hmapInj, hmapSurj⟩
  have hf : Summable f := by
    simpa [f] using (summable_and_tsum_shift_le n hpos hmono 0).1
  let g : X → ℝ := fun x => f (positionMap x)
  have hg : Summable g := by
    exact hf.comp_injective hmapInj
  have hgLeft : Summable (g ∘ Sum.inl) :=
    hg.comp_injective Sum.inl_injective
  have hgStored : Summable (g ∘ Sum.inr) :=
    hg.comp_injective Sum.inr_injective
  have hgExceptional : Summable ((g ∘ Sum.inl) ∘ Sum.inl) :=
    hgLeft.comp_injective Sum.inl_injective
  have hgFinal : Summable ((g ∘ Sum.inl) ∘ Sum.inr) :=
    hgLeft.comp_injective Sum.inr_injective
  have hsplitDomain :
      (∑' x : X, g x) =
        (∑' j : C, f (cfg.remainingPositions j)) +
        (∑' s : ℕ, f (cfg.remainingPositions (k s))) +
        (∑' p : Fin cfg.tails.length × ℕ,
          f ((getTail p.1).positions p.2)) := by
    have hinner := hgExceptional.hasSum.sum hgFinal.hasSum
    have houter := hinner.sum hgStored.hasSum
    simpa [g, positionMap, Function.comp_def] using houter.tsum_eq
  have horiginal :
      (∑' i : ℕ, f i) =
        (∑' j : C, f (cfg.remainingPositions j)) +
        (∑' s : ℕ, f (cfg.remainingPositions (k s))) +
        (∑' p : Fin cfg.tails.length × ℕ,
          f ((getTail p.1).positions p.2)) := by
    rw [← hsplitDomain]
    exact (e.tsum_eq f).symm
  let orbitValue (r : ℕ) : ℝ :=
    (Nat.fib r : ℝ)⁻¹ + √5 / (φ ^ (2 * r) - 1)
  have hfinalValue :
      (∑' s : ℕ, f (cfg.remainingPositions (k s))) = orbitValue m := by
    have heq : (∑' s : ℕ, f (cfg.remainingPositions (k s))) =
        ∑' s : ℕ, (Nat.fib (m * 2 ^ s) : ℝ)⁻¹ := by
      apply tsum_congr
      intro s
      have hv := htail s
      change n (cfg.remainingPositions (k s)) = m * 2 ^ s at hv
      simp only [f, hv]
    rw [heq]
    exact (hasSum_reciprocal_fib_complete_dyadic m hm).tsum_eq
  have hgStored' : Summable (fun p : Fin cfg.tails.length × ℕ =>
      f ((getTail p.1).positions p.2)) := by
    simpa [g, positionMap, Function.comp_def] using hgStored
  have hstoredValue :
      (∑' p : Fin cfg.tails.length × ℕ,
        f ((getTail p.1).positions p.2)) =
      ∑ a : Fin cfg.tails.length, orbitValue (getTail a).root := by
    rw [hgStored'.tsum_prod, tsum_fintype]
    apply Finset.sum_congr rfl
    intro a _
    have heq : (∑' s : ℕ, f ((getTail a).positions s)) =
        ∑' s : ℕ, (Nat.fib ((getTail a).root * 2 ^ s) : ℝ)⁻¹ := by
      apply tsum_congr
      intro s
      simp only [f, (getTail a).values s]
    rw [heq]
    exact (hasSum_reciprocal_fib_complete_dyadic
      (getTail a).root (getTail a).root_pos).tsum_eq
  let root : Option (Fin cfg.tails.length) → ℕ
    | none => m
    | some a => (getTail a).root
  have hrootPos : ∀ a, 0 < root a := by
    intro a
    cases a with
    | none => exact hm
    | some a => exact (getTail a).root_pos
  have hrootInj : Function.Injective root := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some b =>
            exfalso
            have hvFinal : n (cfg.remainingPositions (k 0)) = m := by
              simpa [DyadicDeletionConfig.sequence] using htail 0
            have hvStored : n ((getTail b).positions 0) = (getTail b).root := by
              simpa using (getTail b).values 0
            have hpEq : cfg.remainingPositions (k 0) =
                (getTail b).positions 0 := hmono.injective
              (hvFinal.trans (hab.trans hvStored.symm))
            exact (cfg.remaining_avoids (k 0) (getTail b)
              (List.get_mem cfg.tails b)) ⟨0, hpEq.symm⟩
    | some a =>
        cases b with
        | none =>
            exfalso
            have hvFinal : n (cfg.remainingPositions (k 0)) = m := by
              simpa [DyadicDeletionConfig.sequence] using htail 0
            have hvStored : n ((getTail a).positions 0) = (getTail a).root := by
              simpa using (getTail a).values 0
            have hpEq : cfg.remainingPositions (k 0) =
                (getTail a).positions 0 := hmono.injective
              (hvFinal.trans (hab.symm.trans hvStored.symm))
            exact (cfg.remaining_avoids (k 0) (getTail a)
              (List.get_mem cfg.tails a)) ⟨0, hpEq.symm⟩
        | some b =>
            apply congrArg some
            by_contra hne
            have hvA : n ((getTail a).positions 0) = (getTail a).root := by
              simpa using (getTail a).values 0
            have hvB : n ((getTail b).positions 0) = (getTail b).root := by
              simpa using (getTail b).values 0
            have hpEq : (getTail a).positions 0 =
                (getTail b).positions 0 := hmono.injective
              (hvA.trans (hab.trans hvB.symm))
            have hd := hstoredDisjoint a b hne
            exact (Set.disjoint_left.mp hd
              (show (getTail a).positions 0 ∈ Set.range (getTail a).positions
                from ⟨0, rfl⟩)) ⟨0, hpEq.symm⟩
  let roots : Finset ℕ := Finset.univ.image root
  have hrootsNonempty : roots.Nonempty := by
    exact ⟨root none, Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩
  have hrootsPos : ∀ r ∈ roots, 0 < r := by
    intro r hr
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hr
    exact hrootPos a
  have hirrRoots := irrational_finset_sum_complete_dyadic_values
    roots hrootsNonempty hrootsPos
  have hrootsSum :
      (∑ r ∈ roots, orbitValue r) =
        orbitValue m +
          ∑ a : Fin cfg.tails.length, orbitValue (getTail a).root := by
    dsimp [roots]
    rw [Finset.sum_image hrootInj.injOn]
    rw [Fintype.sum_option]
  have hirrTail : Irrational
      (orbitValue m +
        ∑ a : Fin cfg.tails.length, orbitValue (getTail a).root) := by
    rw [← hrootsSum]
    exact hirrRoots
  let qexc : ℚ := ∑ j : C,
    (Nat.fib (n (cfg.remainingPositions j)) : ℚ)⁻¹
  have hqexc : (qexc : ℝ) =
      ∑' j : C, f (cfg.remainingPositions j) := by
    rw [tsum_fintype]
    simp [qexc, f]
  rw [horiginal, hfinalValue, hstoredValue]
  rw [← hqexc]
  rw [add_assoc]
  exact hirrTail.ratCast_add qexc

end Research


/-!
# Reduction of a rational counterexample to bounded two-adic order
-/

namespace Research

open Real

/-- If the original reciprocal-Fibonacci sum is rational, finitely many
pairwise-disjoint complete dyadic tails can be deleted so that the exact-cover
infinite remainder has uniformly bounded two-adic order. -/
theorem exists_covered_boundedOrder_remainder_of_rational
    (n : ℕ → ℕ) (hpos : ∀ i, 0 < n i) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ i, c * (n i : ℝ) ≤ n (i + 1))
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (r : ℚ)
    (hrat : (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹) = (r : ℝ)) :
    ∃ cfg : DyadicDeletionConfig n,
      cfg.CoversOriginal ∧
      (∃ V : ℕ, ∀ K : ℕ,
        twoAdicOrder (cfg.sequence K) ≤ V) ∧
      cfg.tails.length ≤ q := by
  have hpair := rational_inv_sqrtFive_mem_goldenPair r
  have hpair' : InGoldenPair
      ((√5)⁻¹ * (∑' i : ℕ, (Nat.fib (n i) : ℝ)⁻¹))
      (-((√5)⁻¹ * (r : ℝ))) := by
    simpa [hrat] using hpair
  obtain ⟨cfg, hterm, hcov⟩ :=
    exists_covered_terminal_dyadic_deletion_config
      n hpos hmono c hc hratio q hqpos hq
      (-((√5)⁻¹ * (r : ℝ))) hpair'
  rcases hterm with hbdd | hfinite
  · have hV : ∃ V : ℕ, ∀ K : ℕ,
        twoAdicOrder (cfg.sequence K) ≤ V := by
      simpa only [UnboundedTwoAdicOrder, not_forall, not_exists, not_lt] using hbdd
    exact ⟨cfg, hcov, hV,
      cfg.tails_length_le hmono c hc hratio q hq⟩
  · obtain ⟨m, hm, k, hk, htail, hcomp⟩ := hfinite
    have hirr := irrational_of_covered_config_finite_remainder
      n hpos hmono cfg hcov m hm k hk htail hcomp
    exact False.elim (hirr.ne_rat r hrat)

end Research


/-!
# Stabilized two-adic parity in the bounded-order branch
-/

namespace Research

/-- If the two-adic order of `a` is at most that of `b`, all factors of two in
`a` lie in `gcd(a,b)`, so the reduced quotient is odd. -/
theorem odd_div_gcd_of_twoAdicOrder_le
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hle : twoAdicOrder a ≤ twoAdicOrder b) :
    Odd (a / a.gcd b) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have htwo : 2 ∣ a / a.gcd b := even_iff_two_dvd.mp heven
  obtain ⟨z, hz⟩ := htwo
  have hgcdA : a.gcd b ∣ a := Nat.gcd_dvd_left _ _
  have haFactor : a.gcd b * (a / a.gcd b) = a :=
    Nat.mul_div_cancel' hgcdA
  have htwoGcd : 2 * b.gcd a ∣ a := by
    refine ⟨z, ?_⟩
    calc
      a = a.gcd b * (a / a.gcd b) := haFactor.symm
      _ = a.gcd b * (2 * z) := by rw [hz]
      _ = 2 * b.gcd a * z := by
        rw [Nat.gcd_comm b a]
        ring
  have hlt : twoAdicOrder b < twoAdicOrder a :=
    (two_mul_gcd_dvd_iff_twoAdicOrder_lt b a hb ha).mp htwoGcd
  omega

/-- Uniform boundedness of selected two-adic orders makes the sharp component
period orders attain a global maximum.  Once a maximizing component lies in
the prefix, every later sharp period has two-adic order at most that of the
prefix lcm. -/
theorem exists_eventually_periodOrder_le_prefixOrder
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ < K →
      twoAdicOrder (fibLambertPeriod (n K)) ≤
        twoAdicOrder (sharpPrefixPeriod n K) := by
  let ord : ℕ → ℕ := fun k => twoAdicOrder (fibLambertPeriod (n k))
  have hordBound : ∀ k, ord k ≤ V + 2 := by
    intro k
    dsimp [ord]
    rw [fibLambertPeriod_twoAdicOrder (n k) (hpos k)]
    have hkV := hV k
    split_ifs
    · omega
    · omega
  have hbdd : BddAbove (Set.range ord) := by
    refine ⟨V + 2, ?_⟩
    rintro x ⟨k, rfl⟩
    exact hordBound k
  have hnonempty : (Set.range ord).Nonempty := Set.range_nonempty ord
  have hmaxMem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨K₀, hK₀⟩ := hmaxMem
  refine ⟨K₀, ?_⟩
  intro K hK
  have hKleMax : ord K ≤ sSup (Set.range ord) :=
    le_csSup hbdd ⟨K, rfl⟩
  have hperiodDvd : fibLambertPeriod (n K₀) ∣
      sharpPrefixPeriod n K :=
    fibLambertPeriod_dvd_sharpPrefixPeriod n hK
  have hperiodPos : 0 < fibLambertPeriod (n K₀) := by
    unfold fibLambertPeriod
    split <;> nlinarith [hpos K₀]
  have hprefixPos : 0 < sharpPrefixPeriod n K :=
    sharpPrefixPeriod_pos n hpos K
  have horderDvd : twoAdicOrder (fibLambertPeriod (n K₀)) ≤
      twoAdicOrder (sharpPrefixPeriod n K) := by
    have hfac := (Nat.factorization_le_iff_dvd
      (Nat.ne_of_gt hperiodPos) (Nat.ne_of_gt hprefixPos)).mpr hperiodDvd
    exact hfac 2
  change ord K ≤ twoAdicOrder (sharpPrefixPeriod n K)
  calc
    ord K ≤ sSup (Set.range ord) := hKleMax
    _ = ord K₀ := hK₀.symm
    _ ≤ twoAdicOrder (sharpPrefixPeriod n K) := horderDvd

/-- Consequently, every sufficiently late sharp target has odd quotient after
removing its gcd with the sharp prefix period. -/
theorem exists_eventually_odd_reduced_sharpPeriod
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ < K →
      Odd (fibLambertPeriod (n K) /
        (fibLambertPeriod (n K)).gcd (sharpPrefixPeriod n K)) := by
  obtain ⟨K₀, hK₀⟩ :=
    exists_eventually_periodOrder_le_prefixOrder n hpos V hV
  refine ⟨K₀, ?_⟩
  intro K hK
  apply odd_div_gcd_of_twoAdicOrder_le
  · unfold fibLambertPeriod
    split <;> nlinarith [hpos K]
  · exact sharpPrefixPeriod_pos n hpos K
  · exact hK₀ K hK

end Research


/-!
# Eighth-root gcd dichotomy for arbitrary quadratic totals
-/

namespace Research

open Filter Topology Real goldenRatio

/-- The intrinsic eighth-root large-gcd-or-double dichotomy holds for every
fixed scaled golden total pair, not only for a rational total. -/
theorem eventually_eighthRoot_le_prefixGcd_or_selectedDouble_of_pair
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in atTop,
      2 * targetEighthRoot n K ≤
          (4 * n K).gcd (sharpPrefixPeriod n K) ∨
        ∃ j, K < j ∧ n j = 2 * n K := by
  let ε : ℝ := (((qden : ℕ) : ℝ)⁻¹) ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hevent : ∀ᶠ w : ℕ in atTop,
      2 ≤ w ∧
      (let W : ℕ := w + 1 + w
       (5184 : ℝ) * q ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < (w : ℝ) ^ 8 ∧
          (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < (W : ℝ) ^ 5) ∧
      ((φ⁻¹) ^ (w + 1) *
            (2 * cutoffTailCap (favorableWindowCutoffBound q w)) < 1 ∧
        (φ⁻¹) ^ w *
            (2 * cutoffTailCap (favorableWindowCutoffBound q w)) *
            (2 * cutoffConjugateCap Tconj
              (favorableWindowCutoffBound q w)) < ε) := by
    exact (eventually_ge_atTop 2).and
      ((eventually_polynomialDensity_window c hc q).and
        (eventually_favorableWindow_normCaps q Tconj ε hε))
  have hroot := tendsto_targetEighthRoot_atTop n hmono
  filter_upwards [hroot.eventually hevent] with K hK
  let w := targetEighthRoot n K
  change 2 * w ≤ (4 * n K).gcd (sharpPrefixPeriod n K) ∨
    ∃ j, K < j ∧ n j = 2 * n K
  by_contra hstruct
  push Not at hstruct
  rcases hstruct with ⟨hgsmall, hnoDouble⟩
  have hw : 2 ≤ w := hK.1
  have hd := hK.2.1
  have hncap := hK.2.2
  have hlow : w ^ 8 ≤ n K := targetEighthRoot_pow_le n K
  have hupp : n K ≤ (w + 1) ^ 8 :=
    (target_lt_eighthRoot_add_one_pow n K).le
  have h2w_sq : 2 * w ≤ w ^ 2 := by nlinarith
  have hsquare_eighth : w ^ 2 < w ^ 8 :=
    Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hwindow : 2 * w < n K :=
    (h2w_sq.trans_lt hsquare_eighth).trans_le hlow
  obtain ⟨hfirst, hsecond⟩ := polynomialDensity_of_window_le_target
    c q w (n K) hd.1 hd.2 hlow
  obtain ⟨X, r, v, hPX, hXbound, hX, hv, _hrpos, hrlt,
      hrLeft, hrRight, hrUpper, hsRWindow⟩ :=
    exists_nearHalf_symmetric_window_package
      (sharpPrefixPeriod n K) (n K) w (hpos K) hwindow
        (by omega)
  apply favorable_explicitTarget_pair_contradiction
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq K w X r v (by omega) hPX hXbound hX hv hrlt
      hrLeft hrRight hrUpper hsRWindow hnoDouble hfirst hsecond
  let P := sharpPrefixPeriod n K
  let W := w + 1 + w
  let B := n K * W ^ 8
  let Q := 8 * q * W
  dsimp only
  intro X' G hX' hG hdG
  let H := adaptiveLogCutoffPosition n K G B w w X' q
  have hHupper : H ≤ favorableCutoffUpper n K w q := by
    exact adaptiveLogCutoffPosition_le_favorableCutoffUpper
      n hpos K w q X' G (by omega)
        (by simpa [P] using hX')
        (by simpa [Q, W] using hG)
        (by simpa [Q, W] using hdG)
  have hUpperWindow : favorableCutoffUpper n K w q ≤
      favorableWindowCutoffBound q w :=
    favorableCutoffUpper_le_windowCutoffBound n hpos hmono K w q hupp
  exact favorable_normCaps_of_windowCutoffBound
    Tconj q w H (hHupper.trans hUpperWindow) hncap.1
      (by simpa only [ε] using hncap.2)

end Research


/-!
# Reduced sharp-period bounds in the bounded-order branch
-/

namespace Research

open Filter Real goldenRatio

/-- Multiplying one gcd input by `z` can increase the gcd by at most a factor
`z`. -/
theorem gcd_mul_left_le_mul_gcd
    (z d P : ℕ) (hz : 0 < z) (hd : 0 < d) :
    (z * d).gcd P ≤ z * d.gcd P := by
  have h₁ : P.gcd (z * d) ∣ P.gcd z * P.gcd d :=
    gcd_mul_dvd_mul_gcd P z d
  have h₂ : P.gcd z * P.gcd d ∣ z * P.gcd d :=
    Nat.mul_dvd_mul_right (Nat.gcd_dvd_right P z) (P.gcd d)
  have hdiv : (z * d).gcd P ∣ z * d.gcd P := by
    simpa [Nat.gcd_comm] using h₁.trans h₂
  have htargetPos : 0 < z * d.gcd P :=
    mul_pos hz (Nat.gcd_pos_of_pos_left P hd)
  exact Nat.le_of_dvd htargetPos hdiv

/-- In the bounded-order branch, every sufficiently late target either has an
exact selected double, or its odd reduced sharp-period quotient times the
canonical eighth-root window is at most the sharp period itself. -/
theorem eventually_double_or_odd_reducedPeriod_mul_root_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∀ᶠ K : ℕ in atTop,
      (∃ j, K < j ∧ n j = 2 * n K) ∨
      let d := fibLambertPeriod (n K)
      let Q := d / d.gcd (sharpPrefixPeriod n K)
      Odd Q ∧ Q * targetEighthRoot n K ≤ d := by
  obtain ⟨K₀, hodd⟩ :=
    exists_eventually_odd_reduced_sharpPeriod n hpos V hV
  have hoddEvent : ∀ᶠ K : ℕ in atTop,
      Odd (fibLambertPeriod (n K) /
        (fibLambertPeriod (n K)).gcd (sharpPrefixPeriod n K)) := by
    filter_upwards [eventually_gt_atTop K₀] with K hK
    exact hodd K hK
  have hdich := eventually_eighthRoot_le_prefixGcd_or_selectedDouble_of_pair
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq
  filter_upwards [hoddEvent, hdich] with K hQodd hK
  rcases hK with hG | hdouble
  · right
    dsimp only
    let d := fibLambertPeriod (n K)
    let P := sharpPrefixPeriod n K
    let g := d.gcd P
    let w := targetEighthRoot n K
    have hdpos : 0 < d := by
      dsimp [d]
      unfold fibLambertPeriod
      split <;> nlinarith [hpos K]
    have hPpos : 0 < P := by
      dsimp [P]
      exact sharpPrefixPeriod_pos n hpos K
    have hgpos : 0 < g := by
      dsimp [g]
      exact Nat.gcd_pos_of_pos_left P hdpos
    have hGle : (4 * n K).gcd P ≤ 2 * g := by
      by_cases he : Even (n K)
      · have hd : d = 2 * n K := by simp [d, fibLambertPeriod, he]
        have hfour : 4 * n K = 2 * d := by rw [hd]; ring
        rw [hfour]
        exact gcd_mul_left_le_mul_gcd 2 d P (by omega) hdpos
      · have hd : d = 4 * n K := by simp [d, fibLambertPeriod, he]
        rw [← hd]
        dsimp [g]
        omega
    have hwg : w ≤ g := by
      change 2 * w ≤ (4 * n K).gcd P at hG
      omega
    have hgd : g ∣ d := by
      dsimp [g]
      exact Nat.gcd_dvd_left _ _
    refine ⟨by simpa [d, P, g] using hQodd, ?_⟩
    calc
      (d / g) * w ≤ (d / g) * g := Nat.mul_le_mul_left (d / g) hwg
      _ = g * (d / g) := by ring
      _ = d := Nat.mul_div_cancel' hgd
  · exact Or.inl hdouble

end Research


/-!
# No-double targets in a bounded two-adic branch
-/

namespace Research

open Filter Real goldenRatio

/-- If every target after `B` has its exact double selected later, iterating
those witnesses realizes arbitrarily large two-adic order. -/
theorem exists_large_twoAdicOrder_of_eventually_every_target_doubled
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (B : ℕ)
    (hdouble : ∀ K, B ≤ K →
      ∃ j, K < j ∧ n j = 2 * n K) :
    ∀ r : ℕ, ∃ K, B ≤ K ∧
      twoAdicOrder (n K) = twoAdicOrder (n B) + r := by
  intro r
  induction r with
  | zero => exact ⟨B, le_rfl, by simp⟩
  | succ r ihr =>
      obtain ⟨K, hBK, horder⟩ := ihr
      obtain ⟨j, hKj, hj⟩ := hdouble K hBK
      refine ⟨j, hBK.trans hKj.le, ?_⟩
      rw [hj, twoAdicOrder_two_mul (n K) (hpos K), horder]
      omega

/-- Uniformly bounded two-adic order forces arbitrarily late selected targets
whose exact double is absent from the entire later sequence. -/
theorem exists_no_selectedDouble_ge_of_boundedOrder
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∀ B : ℕ, ∃ K, B ≤ K ∧
      ∀ j, K < j → n j ≠ 2 * n K := by
  intro B
  by_contra hnone
  push Not at hnone
  have hdouble : ∀ K, B ≤ K →
      ∃ j, K < j ∧ n j = 2 * n K := by
    intro K hBK
    obtain ⟨j, hKj, hj⟩ := hnone K hBK
    exact ⟨j, hKj, hj⟩
  obtain ⟨K, _hBK, horder⟩ :=
    exists_large_twoAdicOrder_of_eventually_every_target_doubled
      n hpos B hdouble (V + 1)
  have hbound := hV K
  omega

/-- Combining F-144 with the preceding combinatorial fact yields arbitrarily
late no-double targets whose reduced sharp-period quotient is odd and obeys
the eighth-root product bound. -/
theorem exists_noDouble_odd_reducedPeriod_bound_ge
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∀ B : ℕ, ∃ K, B ≤ K ∧
      (∀ j, K < j → n j ≠ 2 * n K) ∧
      let d := fibLambertPeriod (n K)
      let Q := d / d.gcd (sharpPrefixPeriod n K)
      Odd Q ∧ Q * targetEighthRoot n K ≤ d := by
  have hevent := eventually_double_or_odd_reducedPeriod_mul_root_le
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq V hV
  rw [eventually_atTop] at hevent
  obtain ⟨N, hN⟩ := hevent
  intro B
  obtain ⟨K, hK, hnoDouble⟩ :=
    exists_no_selectedDouble_ge_of_boundedOrder n hpos V hV (max B N)
  have hBK : B ≤ K := (le_max_left B N).trans hK
  have hNK : N ≤ K := (le_max_right B N).trans hK
  have hstruct := hN K hNK
  rcases hstruct with hdouble | hbound
  · obtain ⟨j, hKj, hj⟩ := hdouble
    exact False.elim (hnoDouble j hKj hj)
  · exact ⟨K, hBK, hnoDouble, hbound⟩

end Research


/-!
# Necessity of the parity-sensitive component period
-/

namespace Research

/-- The period `2n` for even indices and `4n` for odd indices is not merely a
usable period: it is the exact divisibility condition for a translation to fix
the entire individual coefficient pattern. -/
theorem fibLambertPeriod_dvd_iff_all_shift_eq
    (n X : ℕ) (hn : 0 < n) :
    fibLambertPeriod n ∣ X ↔
      ∀ m, fibLambertCoeff n (m + X) = fibLambertCoeff n m := by
  constructor
  · intro hdvd m
    obtain ⟨t, rfl⟩ := hdvd
    simpa [mul_comm] using fibLambertCoeff_add_period_mul_minimal n m t
  · intro hall
    by_cases he : Even n
    · have hvalue : fibLambertCoeff n (n + X) = 1 := by
        rw [hall n, fibLambertCoeff_self n hn]
      have hres : (n + X) % (2 * n) = n := by
        unfold fibLambertCoeff at hvalue
        rw [if_pos he] at hvalue
        split at hvalue
        next h => exact h
        next h => norm_num at hvalue
      have hadd : n + X ≡ n + 0 [MOD 2 * n] := by
        change (n + X) % (2 * n) = (n + 0) % (2 * n)
        calc
          (n + X) % (2 * n) = n := hres
          _ = (n + 0) % (2 * n) := by
            rw [add_zero, Nat.mod_eq_of_lt (by omega)]
      have hzero : X ≡ 0 [MOD 2 * n] :=
        (Nat.ModEq.refl n).add_left_cancel hadd
      have hd : 2 * n ∣ X := Nat.modEq_zero_iff_dvd.mp hzero
      simpa [fibLambertPeriod, he] using hd
    · have hvalue : fibLambertCoeff n (n + X) = 1 := by
        rw [hall n, fibLambertCoeff_self n hn]
      have hres : (n + X) % (4 * n) = n := by
        unfold fibLambertCoeff at hvalue
        rw [if_neg he] at hvalue
        split at hvalue
        next h => exact h
        next h₁ =>
          split at hvalue
          next h₃ => norm_num at hvalue
          next h₃ => norm_num at hvalue
      have hadd : n + X ≡ n + 0 [MOD 4 * n] := by
        change (n + X) % (4 * n) = (n + 0) % (4 * n)
        calc
          (n + X) % (4 * n) = n := hres
          _ = (n + 0) % (4 * n) := by
            rw [add_zero, Nat.mod_eq_of_lt (by omega)]
      have hzero : X ≡ 0 [MOD 4 * n] :=
        (Nat.ModEq.refl n).add_left_cancel hadd
      have hd : 4 * n ∣ X := Nat.modEq_zero_iff_dvd.mp hzero
      simpa [fibLambertPeriod, he] using hd

/-- Equivalently, if the sharp period does not divide a shift, some coefficient
of that individual component changes. -/
theorem exists_fibLambertCoeff_ne_of_period_not_dvd
    (n X : ℕ) (hn : 0 < n)
    (hndvd : ¬ fibLambertPeriod n ∣ X) :
    ∃ m, fibLambertCoeff n (m + X) ≠ fibLambertCoeff n m := by
  by_contra hnone
  push Not at hnone
  exact hndvd ((fibLambertPeriod_dvd_iff_all_shift_eq n X hn).mpr hnone)

end Research


/-!
# The only two distinct components sharing one sharp period
-/

namespace Research

/-- Aggregate of the odd component rooted at `a` and its even double.  These
are the only two distinct indices that can have the same sharp period `4a`. -/
def oddDoublePairCoeff (a m : ℕ) : ℤ :=
  fibLambertCoeff a m + fibLambertCoeff (2 * a) m

/-- Exact four-symbol word of the odd/double pair on multiples of `a`. -/
theorem oddDoublePairCoeff_mul
    (a q : ℕ) (ha : 0 < a) (haodd : ¬ Even a) :
    oddDoublePairCoeff a (a * q) =
      if q % 4 = 1 then 1 else if q % 4 = 2 then 1
      else if q % 4 = 3 then -1 else 0 := by
  have heven : Even (2 * a) := ⟨a, by ring⟩
  have hmod : (a * q) % (4 * a) = a * (q % 4) := by
    rw [show 4 * a = a * 4 by ring, Nat.mul_mod_mul_left]
  unfold oddDoublePairCoeff fibLambertCoeff
  rw [if_neg haodd, if_pos heven]
  rw [show 2 * (2 * a) = 4 * a by ring, hmod]
  have hq4 : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : q % 4 <;> simp <;> omega

/-- The odd/double pair still has exact minimal period `4a`; its two components
cannot cancel their shared sharp period. -/
theorem four_mul_dvd_iff_oddDoublePair_all_shift_eq
    (a X : ℕ) (ha : 0 < a) (haodd : ¬ Even a) :
    4 * a ∣ X ↔ ∀ m, oddDoublePairCoeff a (m + X) = oddDoublePairCoeff a m := by
  constructor
  · intro hdvd m
    obtain ⟨t, rfl⟩ := hdvd
    unfold oddDoublePairCoeff
    congr 1
    · simpa [fibLambertPeriod, haodd, mul_comm] using
        fibLambertCoeff_add_period_mul_minimal a m t
    · have heven : Even (2 * a) := ⟨a, by ring⟩
      have hp := fibLambertCoeff_add_period_mul_minimal (2 * a) m t
      rw [fibLambertPeriod, if_pos heven] at hp
      convert hp using 1
      ring_nf
  · intro hall
    have haX : a ∣ X := by
      by_contra hndvd
      have hnotA : ¬ a ∣ a + X := by
        intro hd
        have hsum : a ∣ X + a := by simpa [add_comm] using hd
        exact hndvd ((Nat.dvd_add_iff_left (dvd_refl a)).mpr hsum)
      have hnotTwoA : ¬ 2 * a ∣ a + X := by
        intro hd
        have hd' : a * 2 ∣ a + X := by simpa [mul_comm] using hd
        exact hnotA (dvd_trans (dvd_mul_right a 2) hd')
      have hzero₁ : oddDoublePairCoeff a (a + X) = 0 := by
        unfold oddDoublePairCoeff
        rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ hnotA,
          fibLambertCoeff_eq_zero_of_not_dvd _ _ hnotTwoA]
        norm_num
      have hroot : oddDoublePairCoeff a a = 1 := by
        unfold oddDoublePairCoeff
        rw [fibLambertCoeff_self a ha,
          fibLambertCoeff_eq_zero_of_not_dvd]
        · norm_num
        · intro hd
          have hle := Nat.le_of_dvd ha hd
          omega
      have := hall a
      rw [hzero₁, hroot] at this
      norm_num at this
    obtain ⟨t, rfl⟩ := haX
    have h₁ := hall a
    have h₂ := hall (2 * a)
    have hroot₁ : oddDoublePairCoeff a a = 1 := by
      simpa using oddDoublePairCoeff_mul a 1 ha haodd
    have hroot₂ : oddDoublePairCoeff a (2 * a) = 1 := by
      simpa [mul_comm] using oddDoublePairCoeff_mul a 2 ha haodd
    rw [show a + a * t = a * (t + 1) by ring,
      oddDoublePairCoeff_mul a (t + 1) ha haodd, hroot₁] at h₁
    rw [show 2 * a + a * t = a * (t + 2) by ring,
      oddDoublePairCoeff_mul a (t + 2) ha haodd, hroot₂] at h₂
    have ht4 : t % 4 = 0 := by
      have hrem := Nat.mod_lt t (by norm_num : 0 < 4)
      interval_cases h : t % 4 <;> simp [Nat.add_mod, h] at h₁ h₂ ⊢
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero ht4
    use u
    rw [hu]
    ring

end Research


/-!
# Fibers of the sharp-period map
-/

namespace Research

/-- Two positive indices have the same sharp coefficient period only when they
are equal or form the odd/double pair from F-068. -/
theorem fibLambertPeriod_eq_iff
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    fibLambertPeriod a = fibLambertPeriod b ↔
      a = b ∨ (¬ Even a ∧ b = 2 * a) ∨ (¬ Even b ∧ a = 2 * b) := by
  constructor
  · intro hper
    by_cases hea : Even a
    · by_cases heb : Even b
      · left
        simp [fibLambertPeriod, hea, heb] at hper
        omega
      · right
        right
        refine ⟨heb, ?_⟩
        simp [fibLambertPeriod, hea, heb] at hper
        omega
    · by_cases heb : Even b
      · right
        left
        refine ⟨hea, ?_⟩
        simp [fibLambertPeriod, hea, heb] at hper
        omega
      · left
        simp [fibLambertPeriod, hea, heb] at hper
        omega
  · rintro (rfl | ⟨haodd, rfl⟩ | ⟨hbodd, rfl⟩)
    · rfl
    · have heven : Even (2 * a) := ⟨a, by ring⟩
      simp [fibLambertPeriod, haodd, heven]
      ring
    · have heven : Even (2 * b) := ⟨b, by ring⟩
      simp [fibLambertPeriod, hbodd, heven]
      ring

/-- Every sharp-period fiber on positive indices has at most two elements. -/
theorem card_filter_fibLambertPeriod_eq_le_two
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (P : ℕ) :
    (S.filter fun n => fibLambertPeriod n = P).card ≤ 2 := by
  classical
  by_contra hnot
  have hlt : 2 < (S.filter fun n => fibLambertPeriod n = P).card := by omega
  rw [Finset.two_lt_card] at hlt
  obtain ⟨a, ha, b, hb, c, hc, habne, hacne, hbcne⟩ := hlt
  have haData := Finset.mem_filter.mp ha
  have hbData := Finset.mem_filter.mp hb
  have hcData := Finset.mem_filter.mp hc
  have hab := (fibLambertPeriod_eq_iff a b
    (hpos a haData.1) (hpos b hbData.1)).mp (haData.2.trans hbData.2.symm)
  have hac := (fibLambertPeriod_eq_iff a c
    (hpos a haData.1) (hpos c hcData.1)).mp (haData.2.trans hcData.2.symm)
  have heq : a = b ∨ a = c ∨ b = c := by
    rcases hab with habEq | ⟨haodd, hb2⟩ | ⟨hbodd, ha2b⟩
    · exact Or.inl habEq
    · rcases hac with hacEq | ⟨_, hc2⟩ | ⟨hcodd, ha2c⟩
      · exact Or.inr (Or.inl hacEq)
      · exact Or.inr (Or.inr (by omega))
      · exfalso
        apply haodd
        exact ⟨c, by omega⟩
    · rcases hac with hacEq | ⟨haodd, hc2⟩ | ⟨hcodd, ha2c⟩
      · exact Or.inr (Or.inl hacEq)
      · exfalso
        apply haodd
        exact ⟨b, by omega⟩
      · exact Or.inr (Or.inr (by omega))
  rcases heq with heq | heq | heq
  · exact habne heq
  · exact hacne heq
  · exact hbcne heq

end Research


/-!
# Finite Fourier tools for coefficient-period rigidity
-/

namespace Research

open scoped BigOperators ComplexConjugate

/-- Finite Fourier coefficient at frequency `ζ` over one block of length `L`. -/
noncomputable def cyclicFourier (f : ℕ → ℤ) (L : ℕ) (ζ : ℂ) : ℂ :=
  ∑ m : Fin L, (f m : ℂ) * ζ ^ (m : ℕ)

/-- Range form of the finite Fourier coefficient. -/
theorem cyclicFourier_eq_sum_range (f : ℕ → ℤ) (L : ℕ) (ζ : ℂ) :
    cyclicFourier f L ζ =
      ∑ m ∈ Finset.range L, (f m : ℂ) * ζ ^ m := by
  simpa [cyclicFourier] using
    (Fin.sum_univ_eq_sum_range (fun m => (f m : ℂ) * ζ ^ m) L)

/-- Reindex a repeated period into period position × repetition number and
factor its Fourier coefficient. -/
theorem cyclicFourier_repeat_factor
    (f : ℕ → ℤ) (s q : ℕ) (ζ : ℂ)
    (hperiod : ∀ a < s, ∀ b < q, f (a + s * b) = f a) :
    cyclicFourier f (q * s) ζ =
      (∑ a : Fin s, (f a : ℂ) * ζ ^ (a : ℕ)) *
        ∑ b : Fin q, (ζ ^ s) ^ (b : ℕ) := by
  unfold cyclicFourier
  calc
    (∑ m : Fin (q * s), (f m : ℂ) * ζ ^ (m : ℕ)) =
        ∑ z : Fin q × Fin s,
          (f (finProdFinEquiv z) : ℂ) * ζ ^ ((finProdFinEquiv z : Fin (q * s)) : ℕ) := by
      exact (Equiv.sum_comp finProdFinEquiv
        (fun m : Fin (q * s) => (f m : ℂ) * ζ ^ (m : ℕ))).symm
    _ = ∑ b : Fin q, ∑ a : Fin s,
        (f a : ℂ) * ζ ^ (a : ℕ) * (ζ ^ s) ^ (b : ℕ) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [show ((finProdFinEquiv (b, a) : Fin (q * s)) : ℕ) =
          (a : ℕ) + s * (b : ℕ) by rfl,
        hperiod a a.isLt b b.isLt]
      rw [pow_add, pow_mul]
      ring
    _ = (∑ a : Fin s, (f a : ℂ) * ζ ^ (a : ℕ)) *
        ∑ b : Fin q, (ζ ^ s) ^ (b : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]

/-- If `ζ^L=1` but `ζ^s≠1`, every `s`-periodic contribution has zero Fourier
coefficient over length `L=q s`. -/
theorem cyclicFourier_repeat_eq_zero
    (f : ℕ → ℤ) (s q : ℕ) (ζ : ℂ)
    (hperiod : ∀ a < s, ∀ b < q, f (a + s * b) = f a)
    (hroot : ζ ^ (q * s) = 1) (hne : ζ ^ s ≠ 1) :
    cyclicFourier f (q * s) ζ = 0 := by
  rw [cyclicFourier_repeat_factor f s q ζ hperiod]
  have houter : (∑ b : Fin q, (ζ ^ s) ^ (b : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    rw [geom_sum_eq hne]
    rw [← pow_mul, show s * q = q * s by ring, hroot]
    simp
  rw [houter, mul_zero]

/-- A finite sum over one period is unchanged when its starting point is
translated.  This elementary rotation lemma keeps the Fourier shift argument
independent of any particular model of the cyclic group. -/
theorem sum_range_translate_of_periodic
    {A : Type*} [AddCommGroup A] (g : ℕ → A) (L X : ℕ)
    (hperiod : ∀ m, g (m + L) = g m) :
    (∑ m ∈ Finset.range L, g (m + X)) = ∑ m ∈ Finset.range L, g m := by
  induction X with
  | zero => simp
  | succ X ih =>
      have hrotate :
          (∑ m ∈ Finset.range L, g ((m + 1) + X)) =
            ∑ m ∈ Finset.range L, g (m + X) := by
        have hleft := Finset.sum_range_succ' (fun m => g (m + X)) L
        have hright := Finset.sum_range_succ (fun m => g (m + X)) L
        have hend : g (L + X) = g X := by
          simpa [add_comm] using hperiod X
        rw [hend] at hright
        have heq :
            (∑ m ∈ Finset.range L, g ((m + 1) + X)) + g X =
              (∑ m ∈ Finset.range L, g (m + X)) + g X := by
          simpa using hleft.symm.trans hright
        exact add_right_cancel heq
      calc
        (∑ m ∈ Finset.range L, g (m + (X + 1))) =
            ∑ m ∈ Finset.range L, g ((m + 1) + X) := by
              apply Finset.sum_congr rfl
              intro m _
              congr 1
              omega
        _ = ∑ m ∈ Finset.range L, g (m + X) := hrotate
        _ = ∑ m ∈ Finset.range L, g m := ih

/-- A nonzero Fourier coefficient at a primitive `p`-th root detects every
translation period: if a sequence is both `L`-periodic and `X`-periodic, with
`p ∣ L`, then the nonvanishing coefficient forces `p ∣ X`. -/
theorem primitivePeriod_dvd_of_cyclicFourier_ne_zero
    (f : ℕ → ℤ) (L p X : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ p) (hpL : p ∣ L)
    (hperiodL : ∀ m, f (m + L) = f m)
    (hperiodX : ∀ m, f (m + X) = f m)
    (hne : cyclicFourier f L ζ ≠ 0) :
    p ∣ X := by
  have hζL : ζ ^ L = 1 := (hζ.pow_eq_one_iff_dvd L).2 hpL
  let g : ℕ → ℂ := fun m => (f m : ℂ) * ζ ^ m
  have hgperiod : ∀ m, g (m + L) = g m := by
    intro m
    dsimp [g]
    rw [hperiodL, pow_add, hζL, mul_one]
  have hsumShift := sum_range_translate_of_periodic g L X hgperiod
  have hcf := cyclicFourier_eq_sum_range f L ζ
  have hfactor :
      (∑ m ∈ Finset.range L, g (m + X)) =
        cyclicFourier f L ζ * ζ ^ X := by
    rw [hcf]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [g]
    rw [hperiodX, pow_add]
    ring
  have hsumBase :
      (∑ m ∈ Finset.range L, g m) = cyclicFourier f L ζ := by
    simpa [g] using hcf.symm
  rw [hfactor, hsumBase] at hsumShift
  have hpow : ζ ^ X = 1 := by
    apply (mul_left_cancel₀ hne)
    simpa using hsumShift
  exact (hζ.pow_eq_one_iff_dvd X).1 hpow

/-- The Fourier coefficient of an even-index Lambert component at its sharp
period consists of its single support point. -/
theorem cyclicFourier_fibLambertCoeff_even
    (n : ℕ) (hn : 0 < n) (heven : Even n) (ζ : ℂ) :
    cyclicFourier (fibLambertCoeff n) (2 * n) ζ = ζ ^ n := by
  rw [cyclicFourier_eq_sum_range]
  rw [Finset.sum_eq_single n]
  · rw [fibLambertCoeff_self n hn]
    norm_num
  · intro m hm hmn
    have hmlt : m < 2 * n := Finset.mem_range.mp hm
    have hmod : m % (2 * n) = m := Nat.mod_eq_of_lt hmlt
    simp [fibLambertCoeff, heven, hmod, hmn]
  · intro hnmem
    exact (hnmem (Finset.mem_range.mpr (by omega))).elim

/-- The Fourier coefficient of an odd-index Lambert component at its sharp
period is the difference of its two signed support points. -/
theorem cyclicFourier_fibLambertCoeff_odd
    (n : ℕ) (hn : 0 < n) (hodd : ¬ Even n) (ζ : ℂ) :
    cyclicFourier (fibLambertCoeff n) (4 * n) ζ =
      ζ ^ n - ζ ^ (3 * n) := by
  rw [cyclicFourier_eq_sum_range]
  let T : Finset ℕ := {n, 3 * n}
  have hsub : T ⊆ Finset.range (4 * n) := by
    intro m hm
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp <;> omega
  have hsum :
      (∑ m ∈ T, (fibLambertCoeff n m : ℂ) * ζ ^ m) =
        ∑ m ∈ Finset.range (4 * n),
          (fibLambertCoeff n m : ℂ) * ζ ^ m := by
    apply Finset.sum_subset hsub
    intro m hmRange hmT
    have hmlt : m < 4 * n := Finset.mem_range.mp hmRange
    have hmod : m % (4 * n) = m := Nat.mod_eq_of_lt hmlt
    have hneN : m ≠ n := by
      intro h
      apply hmT
      simp [T, h]
    have hneThree : m ≠ 3 * n := by
      intro h
      apply hmT
      simp [T, h]
    simp [fibLambertCoeff, hodd, hmod, hneN, hneThree]
  rw [← hsum]
  have hne : n ≠ 3 * n := by omega
  have hnmod : n % (4 * n) = n := Nat.mod_eq_of_lt (by omega)
  have hthreeMod : (3 * n) % (4 * n) = 3 * n :=
    Nat.mod_eq_of_lt (by omega)
  simp [T, fibLambertCoeff, hodd, hnmod, hthreeMod, hne, hne.symm]
  ring

/-- Finite Fourier coefficients are additive in their coefficient word. -/
theorem cyclicFourier_add (f g : ℕ → ℤ) (L : ℕ) (ζ : ℂ) :
    cyclicFourier (fun m => f m + g m) L ζ =
      cyclicFourier f L ζ + cyclicFourier g L ζ := by
  unfold cyclicFourier
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  push_cast
  ring

/-- A single Lambert component has a nonzero Fourier coefficient at every
primitive root of its sharp period. -/
theorem cyclicFourier_fibLambertCoeff_ne_zero
    (n : ℕ) (hn : 0 < n) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (fibLambertPeriod n)) :
    cyclicFourier (fibLambertCoeff n) (fibLambertPeriod n) ζ ≠ 0 := by
  by_cases heven : Even n
  · rw [fibLambertPeriod, if_pos heven,
      cyclicFourier_fibLambertCoeff_even n hn heven]
    exact pow_ne_zero _ (hζ.ne_zero (by simp [fibLambertPeriod, heven, hn.ne']))
  · rw [fibLambertPeriod, if_neg heven,
      cyclicFourier_fibLambertCoeff_odd n hn heven]
    have hζne : ζ ≠ 0 := hζ.ne_zero (by simp [fibLambertPeriod, heven, hn.ne'])
    have hpowNe : ζ ^ (2 * n) ≠ 1 := by
      intro hpow
      have hdvd := (hζ.pow_eq_one_iff_dvd (2 * n)).1 hpow
      simp only [fibLambertPeriod, if_neg heven] at hdvd
      have hle : 4 * n ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [show 3 * n = n + 2 * n by omega, pow_add]
    intro hzero
    have hfac : ζ ^ n * (1 - ζ ^ (2 * n)) = 0 := by
      linear_combination hzero
    rcases mul_eq_zero.mp hfac with hleft | hright
    · exact (pow_ne_zero n hζne) hleft
    · exact hpowNe (sub_eq_zero.mp hright).symm

/-- Fourier coefficient of the only possible two-element sharp-period fiber. -/
theorem cyclicFourier_oddDoublePairCoeff
    (a : ℕ) (ha : 0 < a) (haodd : ¬ Even a) (ζ : ℂ) :
    cyclicFourier (oddDoublePairCoeff a) (4 * a) ζ =
      ζ ^ a + ζ ^ (2 * a) - ζ ^ (3 * a) := by
  have heven : Even (2 * a) := ⟨a, by ring⟩
  unfold oddDoublePairCoeff
  rw [cyclicFourier_add,
    cyclicFourier_fibLambertCoeff_odd a ha haodd,
    show 4 * a = 2 * (2 * a) by ring,
    cyclicFourier_fibLambertCoeff_even (2 * a) (by omega) heven]
  ring

/-- The odd/double fiber has a nonzero Fourier coefficient at a primitive root
of its common sharp period. -/
theorem cyclicFourier_oddDoublePairCoeff_ne_zero
    (a : ℕ) (ha : 0 < a) (haodd : ¬ Even a) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (4 * a)) :
    cyclicFourier (oddDoublePairCoeff a) (4 * a) ζ ≠ 0 := by
  rw [cyclicFourier_oddDoublePairCoeff a ha haodd]
  let w : ℂ := ζ ^ a
  have hw4 : (w ^ 2) ^ 2 = 1 := by
    calc
      (w ^ 2) ^ 2 = ζ ^ (4 * a) := by
        dsimp [w]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = 1 := hζ.pow_eq_one
  have hw2ne : w ^ 2 ≠ 1 := by
    intro hw
    have hpow : ζ ^ (2 * a) = 1 := by
      calc
        ζ ^ (2 * a) = (ζ ^ a) ^ 2 := by
          rw [← pow_mul]
          congr 1
          ring
        _ = 1 := hw
    have hdvd := (hζ.pow_eq_one_iff_dvd (2 * a)).1 hpow
    have hle : 4 * a ≤ 2 * a := Nat.le_of_dvd (by omega) hdvd
    omega
  have hw2 : w ^ 2 = -1 :=
    (sq_eq_one_iff.mp hw4).resolve_left hw2ne
  have hw3 : w ^ 3 = -w := by
    rw [show 3 = 1 + 2 by norm_num, pow_add, pow_one, hw2]
    ring
  have hpowTwo : ζ ^ (2 * a) = w ^ 2 := by
    dsimp [w]
    rw [← pow_mul]
    congr 1
    ring
  have hpowThree : ζ ^ (3 * a) = w ^ 3 := by
    dsimp [w]
    rw [← pow_mul]
    congr 1
    ring
  rw [show ζ ^ a = w by rfl, hpowTwo, hpowThree]
  intro hzero
  have hwlin : 2 * w = 1 := by
    rw [hw2, hw3] at hzero
    linear_combination hzero
  have hcontra : (4 : ℂ) * w ^ 2 = 1 := by
    calc
      (4 : ℂ) * w ^ 2 = (2 * w) ^ 2 := by ring
      _ = 1 := by rw [hwlin]; norm_num
  rw [hw2] at hcontra
  norm_num at hcontra

/-- Aggregate Lambert coefficient word attached to a finite set of indices. -/
def finsetFibLambertCoeff (S : Finset ℕ) (m : ℕ) : ℤ :=
  ∑ n ∈ S, fibLambertCoeff n m

/-- Least common multiple of all sharp component periods in a finite set. -/
def finsetFibLambertPeriod (S : Finset ℕ) : ℕ :=
  S.lcm fibLambertPeriod

lemma fibLambertPeriod_pos {n : ℕ} (hn : 0 < n) :
    0 < fibLambertPeriod n := by
  unfold fibLambertPeriod
  split_ifs <;> omega

lemma finsetFibLambertPeriod_pos
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) :
    0 < finsetFibLambertPeriod S := by
  unfold finsetFibLambertPeriod
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  rw [Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨n, hnS, hnzero⟩ := hzero
  exact (fibLambertPeriod_pos (hpos n hnS)).ne' hnzero

lemma fibLambertPeriod_dvd_finsetPeriod
    {S : Finset ℕ} {n : ℕ} (hnS : n ∈ S) :
    fibLambertPeriod n ∣ finsetFibLambertPeriod S := by
  exact Finset.dvd_lcm hnS

/-- Fourier transform commutes with the finite sum over selected indices. -/
theorem cyclicFourier_finsetFibLambertCoeff
    (S : Finset ℕ) (L : ℕ) (ζ : ℂ) :
    cyclicFourier (finsetFibLambertCoeff S) L ζ =
      ∑ n ∈ S, cyclicFourier (fibLambertCoeff n) L ζ := by
  classical
  simp only [cyclicFourier_eq_sum_range, finsetFibLambertCoeff]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Any common multiple of the sharp component periods is a period of the
finite aggregate word. -/
theorem finsetFibLambertCoeff_add_commonPeriod
    (S : Finset ℕ) (L m : ℕ)
    (hdiv : ∀ n ∈ S, fibLambertPeriod n ∣ L) :
    finsetFibLambertCoeff S (m + L) = finsetFibLambertCoeff S m := by
  classical
  unfold finsetFibLambertCoeff
  apply Finset.sum_congr rfl
  intro n hnS
  obtain ⟨t, ht⟩ := hdiv n hnS
  simpa [ht, mul_comm] using
    fibLambertCoeff_add_period_mul_minimal n m t

/-- A component whose sharp period does not contain the tested primitive
frequency has zero Fourier coefficient over any common ambient period. -/
theorem cyclicFourier_fibLambertCoeff_eq_zero_of_not_dvd
    (n L q : ℕ) (ζ : ℂ)
    (hperiod : fibLambertPeriod n ∣ L)
    (hζ : IsPrimitiveRoot ζ q) (hqL : q ∣ L)
    (hnot : ¬ q ∣ fibLambertPeriod n) :
    cyclicFourier (fibLambertCoeff n) L ζ = 0 := by
  obtain ⟨r, hr⟩ := hperiod
  have hcomponent : ∀ a < fibLambertPeriod n, ∀ b < r,
      fibLambertCoeff n (a + fibLambertPeriod n * b) =
        fibLambertCoeff n a := by
    intro a ha b hb
    simpa [mul_comm] using
      fibLambertCoeff_add_period_mul_minimal n a b
  have hroot : ζ ^ (r * fibLambertPeriod n) = 1 := by
    calc
      ζ ^ (r * fibLambertPeriod n) =
          ζ ^ (fibLambertPeriod n * r) := by rw [mul_comm]
      _ = ζ ^ L := by rw [hr]
      _ = 1 := (hζ.pow_eq_one_iff_dvd L).2 hqL
  have hne : ζ ^ fibLambertPeriod n ≠ 1 := by
    intro heq
    exact hnot ((hζ.pow_eq_one_iff_dvd _).1 heq)
  rw [hr]
  simpa [mul_comm] using cyclicFourier_repeat_eq_zero
    (fibLambertCoeff n) (fibLambertPeriod n) r ζ hcomponent hroot hne

/-- Repeating a component over an ambient common period multiplies its
primitive-period Fourier coefficient by the positive repetition count. -/
theorem cyclicFourier_fibLambertCoeff_repeat
    (n r : ℕ) (ζ : ℂ)
    (hroot : ζ ^ fibLambertPeriod n = 1) :
    cyclicFourier (fibLambertCoeff n) (r * fibLambertPeriod n) ζ =
      cyclicFourier (fibLambertCoeff n) (fibLambertPeriod n) ζ * r := by
  have hcomponent : ∀ a < fibLambertPeriod n, ∀ b < r,
      fibLambertCoeff n (a + fibLambertPeriod n * b) =
        fibLambertCoeff n a := by
    intro a ha b hb
    simpa [mul_comm] using
      fibLambertCoeff_add_period_mul_minimal n a b
  rw [cyclicFourier_repeat_factor _ _ _ _ hcomponent, hroot]
  unfold cyclicFourier
  simp

/-- Every nonempty fiber of equal sharp periods has a nonzero primitive
Fourier coefficient.  F-069 reduces the fiber to a singleton or to the unique
odd/double pair, and both cases were computed above. -/
theorem cyclicFourier_periodFiber_ne_zero
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (P : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ P)
    (hnonempty : ∃ n ∈ S, fibLambertPeriod n = P) :
    cyclicFourier
      (finsetFibLambertCoeff
        (S.filter fun n => fibLambertPeriod n = P)) P ζ ≠ 0 := by
  classical
  let T := S.filter fun n => fibLambertPeriod n = P
  change cyclicFourier (finsetFibLambertCoeff T) P ζ ≠ 0
  have hTcard : T.card ≤ 2 := by
    dsimp [T]
    exact card_filter_fibLambertPeriod_eq_le_two S hpos P
  obtain ⟨n, hnS, hnP⟩ := hnonempty
  have hnT : n ∈ T := by simp [T, hnS, hnP]
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨n, hnT⟩
  have hcard : T.card = 1 ∨ T.card = 2 := by omega
  rcases hcard with hcard | hcard
  · obtain ⟨a, hTa⟩ := Finset.card_eq_one.mp hcard
    have haT : a ∈ T := by simp [hTa]
    have haData : a ∈ S ∧ fibLambertPeriod a = P := by
      simpa [T] using haT
    have hζa : IsPrimitiveRoot ζ (fibLambertPeriod a) := by
      simpa [haData.2] using hζ
    have hne := cyclicFourier_fibLambertCoeff_ne_zero
      a (hpos a haData.1) ζ hζa
    rw [hTa]
    have hfun : finsetFibLambertCoeff {a} = fibLambertCoeff a := by
      funext m
      simp [finsetFibLambertCoeff]
    rw [hfun]
    simpa [haData.2] using hne
  · obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hcard
    have haT : a ∈ T := by simp [hTab]
    have hbT : b ∈ T := by simp [hTab]
    have haData : a ∈ S ∧ fibLambertPeriod a = P := by
      simpa [T] using haT
    have hbData : b ∈ S ∧ fibLambertPeriod b = P := by
      simpa [T] using hbT
    have hclass := (fibLambertPeriod_eq_iff a b
      (hpos a haData.1) (hpos b hbData.1)).mp
        (haData.2.trans hbData.2.symm)
    rcases hclass with heq | ⟨haodd, hb⟩ | ⟨hbodd, ha⟩
    · exact (hab heq).elim
    · subst b
      have hP : P = 4 * a := by
        rw [← haData.2]
        simp [fibLambertPeriod, haodd]
      have hpair := cyclicFourier_oddDoublePairCoeff_ne_zero
        a (hpos a haData.1) haodd ζ (by simpa [hP] using hζ)
      rw [hTab, hP]
      have hfun : finsetFibLambertCoeff {a, 2 * a} =
          oddDoublePairCoeff a := by
        funext m
        simp [finsetFibLambertCoeff, oddDoublePairCoeff,
          ne_of_gt (hpos a haData.1)]
      rw [hfun]
      exact hpair
    · subst a
      have hP : P = 4 * b := by
        rw [← hbData.2]
        simp [fibLambertPeriod, hbodd]
      have hpair := cyclicFourier_oddDoublePairCoeff_ne_zero
        b (hpos b hbData.1) hbodd ζ (by simpa [hP] using hζ)
      rw [hTab, hP]
      have hfun : finsetFibLambertCoeff {2 * b, b} =
          oddDoublePairCoeff b := by
        funext m
        simp [finsetFibLambertCoeff, oddDoublePairCoeff,
          ne_of_gt (hpos b hbData.1), add_comm]
      rw [hfun]
      exact hpair

/-- A divisibility-maximal sharp period contributes a nonzero Fourier
frequency to the entire finite aggregate.  Components not containing this
frequency vanish; maximality says every component containing it lies in the
single noncancelling equal-period fiber. -/
theorem cyclicFourier_finset_ne_zero_of_maximal_period
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (q : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ q)
    (hnonempty : ∃ n ∈ S, fibLambertPeriod n = q)
    (hmax : ∀ n ∈ S, q ∣ fibLambertPeriod n →
      fibLambertPeriod n = q) :
    cyclicFourier (finsetFibLambertCoeff S)
      (finsetFibLambertPeriod S) ζ ≠ 0 := by
  classical
  let L := finsetFibLambertPeriod S
  have hLpos : 0 < L := finsetFibLambertPeriod_pos S hpos
  obtain ⟨a, haS, haPeriod⟩ := hnonempty
  have hqL : q ∣ L := by
    rw [← haPeriod]
    exact fibLambertPeriod_dvd_finsetPeriod haS
  obtain ⟨r, hr⟩ := hqL
  have hrpos : 0 < r := by
    by_contra hrnot
    have hrzero : r = 0 := by omega
    subst r
    simp at hr
    exact hLpos.ne' hr
  have hterm : ∀ n ∈ S,
      cyclicFourier (fibLambertCoeff n) L ζ =
        if fibLambertPeriod n = q then
          cyclicFourier (fibLambertCoeff n) q ζ * r else 0 := by
    intro n hnS
    split_ifs with heq
    · have hrep := cyclicFourier_fibLambertCoeff_repeat n r ζ (by
        rw [heq]
        exact hζ.pow_eq_one)
      rw [heq] at hrep
      rw [hr]
      simpa [mul_comm] using hrep
    · apply cyclicFourier_fibLambertCoeff_eq_zero_of_not_dvd
        n L q ζ
        (fibLambertPeriod_dvd_finsetPeriod hnS) hζ
        (by rw [hr]; exact dvd_mul_right q r)
      intro hdvd
      exact heq (hmax n hnS hdvd)
  have htransform :
      cyclicFourier (finsetFibLambertCoeff S) L ζ =
        cyclicFourier
          (finsetFibLambertCoeff
            (S.filter fun n => fibLambertPeriod n = q)) q ζ * r := by
    rw [cyclicFourier_finsetFibLambertCoeff]
    calc
      (∑ n ∈ S, cyclicFourier (fibLambertCoeff n) L ζ) =
          ∑ n ∈ S, if fibLambertPeriod n = q then
            cyclicFourier (fibLambertCoeff n) q ζ * r else 0 := by
              apply Finset.sum_congr rfl
              intro n hnS
              exact hterm n hnS
      _ = ∑ n ∈ (S.filter fun n => fibLambertPeriod n = q),
            cyclicFourier (fibLambertCoeff n) q ζ * r := by
              rw [Finset.sum_filter]
      _ = (∑ n ∈ (S.filter fun n => fibLambertPeriod n = q),
            cyclicFourier (fibLambertCoeff n) q ζ) * r := by
              rw [Finset.sum_mul]
      _ = cyclicFourier
          (finsetFibLambertCoeff
            (S.filter fun n => fibLambertPeriod n = q)) q ζ * r := by
              rw [cyclicFourier_finsetFibLambertCoeff]
  change cyclicFourier (finsetFibLambertCoeff S) L ζ ≠ 0
  rw [htransform]
  exact mul_ne_zero
    (cyclicFourier_periodFiber_ne_zero S hpos q ζ hζ
      ⟨a, haS, haPeriod⟩)
    (by exact_mod_cast hrpos.ne')

/-- The lcm of the parity-sensitive sharp periods is the exact translation
period of every nonempty finite aggregate (and the statement also handles the
empty set).  In particular, periods belonging to different components cannot
cancel one another. -/
theorem finsetFibLambertPeriod_dvd_iff_all_shift_eq
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (X : ℕ) :
    finsetFibLambertPeriod S ∣ X ↔
      ∀ m, finsetFibLambertCoeff S (m + X) =
        finsetFibLambertCoeff S m := by
  classical
  constructor
  · intro hdiv m
    exact finsetFibLambertCoeff_add_commonPeriod S X m fun n hnS =>
      dvd_trans (fibLambertPeriod_dvd_finsetPeriod hnS) hdiv
  · intro hperiodX
    unfold finsetFibLambertPeriod
    apply Finset.lcm_dvd
    intro n hnS
    let U := (S.image fibLambertPeriod).filter
      (fun d => fibLambertPeriod n ∣ d)
    have hnU : fibLambertPeriod n ∈ U := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨n, hnS, rfl⟩, dvd_rfl⟩
    have hUne : U.Nonempty := ⟨fibLambertPeriod n, hnU⟩
    let q := U.max' hUne
    have hqU : q ∈ U := Finset.max'_mem U hUne
    have hqData : q ∈ S.image fibLambertPeriod ∧
        fibLambertPeriod n ∣ q := by
      simpa [U] using hqU
    obtain ⟨a, haS, haPeriod⟩ := Finset.mem_image.mp hqData.1
    have hqpos : 0 < q := by
      rw [← haPeriod]
      exact fibLambertPeriod_pos (hpos a haS)
    have hmax : ∀ j ∈ S, q ∣ fibLambertPeriod j →
        fibLambertPeriod j = q := by
      intro j hjS hqj
      have hjU : fibLambertPeriod j ∈ U := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨j, hjS, rfl⟩,
          dvd_trans hqData.2 hqj⟩
      have hjle : fibLambertPeriod j ≤ q := Finset.le_max' U _ hjU
      have hqle : q ≤ fibLambertPeriod j :=
        Nat.le_of_dvd (fibLambertPeriod_pos (hpos j hjS)) hqj
      omega
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
    have hζ : IsPrimitiveRoot ζ q :=
      Complex.isPrimitiveRoot_exp q hqpos.ne'
    have hqL : q ∣ finsetFibLambertPeriod S := by
      rw [← haPeriod]
      exact fibLambertPeriod_dvd_finsetPeriod haS
    have hFourier : cyclicFourier (finsetFibLambertCoeff S)
        (finsetFibLambertPeriod S) ζ ≠ 0 :=
      cyclicFourier_finset_ne_zero_of_maximal_period S hpos q ζ hζ
        ⟨a, haS, haPeriod⟩ hmax
    have hperiodL : ∀ m,
        finsetFibLambertCoeff S
          (m + finsetFibLambertPeriod S) =
            finsetFibLambertCoeff S m := fun m =>
      finsetFibLambertCoeff_add_commonPeriod S
        (finsetFibLambertPeriod S) m fun j hjS =>
          fibLambertPeriod_dvd_finsetPeriod hjS
    have hqX : q ∣ X :=
      primitivePeriod_dvd_of_cyclicFourier_ne_zero
        (finsetFibLambertCoeff S) (finsetFibLambertPeriod S) q X ζ
        hζ hqL hperiodL hperiodX hFourier
    exact dvd_trans hqData.2 hqX

/-- Equivalent exact-minimal-period formulation. -/
theorem finsetFibLambertCoeff_exact_period
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) :
    (∀ m, finsetFibLambertCoeff S
        (m + finsetFibLambertPeriod S) = finsetFibLambertCoeff S m) ∧
      ∀ X, (∀ m, finsetFibLambertCoeff S (m + X) =
        finsetFibLambertCoeff S m) → finsetFibLambertPeriod S ∣ X := by
  constructor
  · exact fun m => finsetFibLambertCoeff_add_commonPeriod S
      (finsetFibLambertPeriod S) m fun n hnS =>
        fibLambertPeriod_dvd_finsetPeriod hnS
  · intro X hX
    exact (finsetFibLambertPeriod_dvd_iff_all_shift_eq S hpos X).2 hX

end Research


/-!
# Isolating a finite dyadic completion chain as one target
-/

namespace Research

/-- The finite set of indices in the first `R` levels of a dyadic ray. -/
def dyadicChainIndexSet (n R : ℕ) : Finset ℕ :=
  (Finset.range R).image fun j => n * 2 ^ j

lemma finsetFibLambertCoeff_dyadicChainIndexSet
    (n R m : ℕ) (hn : 0 < n) :
    finsetFibLambertCoeff (dyadicChainIndexSet n R) m =
      dyadicChainCoeff n R m := by
  classical
  unfold finsetFibLambertCoeff dyadicChainIndexSet dyadicChainCoeff
  rw [Finset.sum_image]
  intro a _ b _ hab
  apply Nat.pow_right_injective (by omega : 2 ≤ 2)
  exact Nat.mul_left_cancel hn hab

lemma root_mem_dyadicChainIndexSet
    (n R : ℕ) (hR : 0 < R) :
    n ∈ dyadicChainIndexSet n R := by
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_range.mpr hR, by simp⟩

lemma pos_of_mem_dyadicChainIndexSet
    (n R x : ℕ) (hn : 0 < n) (hx : x ∈ dyadicChainIndexSet n R) :
    0 < x := by
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hx
  positivity

/-- A finite nonempty selected doubling chain rooted at a genuinely new sharp
period can itself be isolated by a prefix-period multiple.  The positions of
the chain need not be consecutive in the selected sequence. -/
theorem exists_dyadicChain_sandwiched_pattern_of_new_rootPeriod
    (n R P L J : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hnew : ¬ fibLambertPeriod n ∣ P)
    (hL : 3 * L < n) (hJ : 3 * J < n) :
    ∃ A X : ℕ, 0 < A ∧ P ∣ X ∧ X < (4 * n) * P ∧
      (∀ s < L, dyadicChainCoeff n R (A + s + X) =
        dyadicChainCoeff n R (A + s)) ∧
      dyadicChainCoeff n R (A + L + X) ≠
        dyadicChainCoeff n R (A + L) ∧
      (∀ s < J, dyadicChainCoeff n R (A + L + 1 + s + X) =
        dyadicChainCoeff n R (A + L + 1 + s)) := by
  classical
  have hPpos : 0 < P := by
    by_contra hP
    have hP0 : P = 0 := by omega
    exact hnew (by rw [hP0]; exact dvd_zero _)
  by_cases hnP : n ∣ P
  · let S := dyadicChainIndexSet n R
    let D := finsetFibLambertPeriod S
    have hnS : n ∈ S := root_mem_dyadicChainIndexSet n R hR
    have hSpos : ∀ x ∈ S, 0 < x := by
      intro x hx
      exact pos_of_mem_dyadicChainIndexSet n R x hn hx
    have hDpos : 0 < D := finsetFibLambertPeriod_pos S hSpos
    have hpD : fibLambertPeriod n ∣ D :=
      fibLambertPeriod_dvd_finsetPeriod hnS
    have hDnot : ¬ D ∣ P := fun hDP => hnew (hpD.trans hDP)
    have hnotAll : ¬ ∀ m,
        finsetFibLambertCoeff S (m + P) =
          finsetFibLambertCoeff S m := by
      intro hall
      exact hDnot
        ((finsetFibLambertPeriod_dvd_iff_all_shift_eq S hSpos P).mpr hall)
    push Not at hnotAll
    obtain ⟨m₀, hm₀⟩ := hnotAll
    have hmismatch₀ : dyadicChainCoeff n R (m₀ + P) ≠
        dyadicChainCoeff n R m₀ := by
      simpa [S, finsetFibLambertCoeff_dyadicChainIndexSet n R _ hn] using hm₀
    have hnm₀ : n ∣ m₀ := by
      by_contra hnot
      have hnotShift : ¬n ∣ m₀ + P := by
        intro hd
        exact hnot ((Nat.dvd_add_iff_left hnP).mpr hd)
      exact hmismatch₀ (by
        rw [dyadicChainCoeff_eq_zero_of_not_dvd n R m₀ hnot,
          dyadicChainCoeff_eq_zero_of_not_dvd n R (m₀ + P) hnotShift])
    have hnPeriod : n ∣ fibLambertPeriod n := by
      unfold fibLambertPeriod
      split_ifs <;> exact dvd_mul_left n _
    have hnD : n ∣ D := hnPeriod.trans hpD
    have hchainPeriod (x : ℕ) :
        dyadicChainCoeff n R (x + D) = dyadicChainCoeff n R x := by
      have hfin := finsetFibLambertCoeff_add_commonPeriod S D x
        (fun y hy => fibLambertPeriod_dvd_finsetPeriod hy)
      simpa [S, finsetFibLambertCoeff_dyadicChainIndexSet n R _ hn] using hfin
    let m := m₀ + D
    let A := m - L
    have hmn : n ≤ m := by
      have hnDle : n ≤ D := Nat.le_of_dvd hDpos hnD
      dsimp [m]
      omega
    have hmpos : 0 < m := hn.trans_le hmn
    have hnM : n ∣ m := by
      dsimp [m]
      exact Nat.dvd_add hnm₀ hnD
    have hAL : A + L = m := by dsimp [A]; omega
    have hmismatch : dyadicChainCoeff n R (m + P) ≠
        dyadicChainCoeff n R m := by
      have hleft : dyadicChainCoeff n R (m + P) =
          dyadicChainCoeff n R (m₀ + P) := by
        rw [show m + P = (m₀ + P) + D by dsimp [m]; omega,
          hchainPeriod]
      have hright : dyadicChainCoeff n R m =
          dyadicChainCoeff n R m₀ := by
        simpa [m] using hchainPeriod m₀
      intro heq
      exact hmismatch₀ (hleft.symm.trans (heq.trans hright))
    have hnotBefore (s : ℕ) (hs : s < L) : ¬n ∣ A + s := by
      intro hd
      have hdiff : n ∣ m - (A + s) := Nat.dvd_sub hnM hd
      have heq : m - (A + s) = L - s := by dsimp [A]; omega
      rw [heq] at hdiff
      have hposDiff : 0 < L - s := by omega
      have hle := Nat.le_of_dvd hposDiff hdiff
      omega
    have hzeroBefore (s : ℕ) (hs : s < L) :
        dyadicChainCoeff n R (A + s) = 0 :=
      dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hnotBefore s hs)
    have hnotAfter (s : ℕ) (hs : s < J) :
        ¬n ∣ A + L + 1 + s := by
      rw [hAL]
      intro hd
      have hdiff : n ∣ (m + (1 + s)) - m :=
        Nat.dvd_sub (by simpa [add_assoc] using hd) hnM
      have heq : (m + (1 + s)) - m = 1 + s := by omega
      rw [heq] at hdiff
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + s) hdiff
      omega
    have hzeroAfter (s : ℕ) (hs : s < J) :
        dyadicChainCoeff n R (A + L + 1 + s) = 0 :=
      dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hnotAfter s hs)
    refine ⟨A, P, ?_, dvd_rfl, ?_, ?_, ?_, ?_⟩
    · dsimp [A]
      omega
    · nlinarith
    · intro s hs
      have hz := hzeroBefore s hs
      have hnshift : ¬ n ∣ A + s + P := by
        rw [← Nat.dvd_add_iff_left hnP]
        exact hnotBefore s hs
      rw [hz, dyadicChainCoeff_eq_zero_of_not_dvd n R _ hnshift]
    · simpa [hAL, add_assoc] using hmismatch
    · intro s hs
      have hz := hzeroAfter s hs
      have hnshift : ¬ n ∣ A + L + 1 + s + P := by
        rw [← Nat.dvd_add_iff_left hnP]
        exact hnotAfter s hs
      rw [hz, dyadicChainCoeff_eq_zero_of_not_dvd n R _ hnshift]
  · obtain ⟨u₀, r, hr, hrLower, hrUpper⟩ :=
      exists_mul_mod_between_thirds P n hn hnP
    let u := u₀ % n
    let X := P * u
    let A := n - L
    have hu : u < n := Nat.mod_lt _ hn
    have hrX : r = X % n := by
      dsimp [X, u]
      rw [Nat.mul_mod]
      simpa [Nat.mul_mod] using hr
    have hrpos : 0 < r := by nlinarith
    have hrlt : r < n := by
      rw [hrX]
      exact Nat.mod_lt _ hn
    have hLr : L < r := by nlinarith
    have hrJ : r + J < n := by nlinarith
    have hAL : A + L = n := by dsimp [A]; omega
    have hXbound : X < (4 * n) * P := by
      dsimp [X]
      have : P * u < P * n := Nat.mul_lt_mul_of_pos_left hu hPpos
      nlinarith
    have hpreBase (s : ℕ) (hs : s < L) :
        ¬n ∣ A + s := by
      intro hd
      have hapos : 0 < A + s := by dsimp [A]; omega
      have hale : n ≤ A + s := Nat.le_of_dvd hapos hd
      dsimp [A] at hale
      omega
    have hpreShift (s : ℕ) (hs : s < L) :
        ¬n ∣ A + s + X := by
      intro hd
      have hmod0 : (A + s + X) % n = 0 := Nat.mod_eq_zero_of_dvd hd
      have htpos : 0 < r - L + s := by omega
      have htlt : r - L + s < n := by omega
      have hmod : (A + s + X) % n = r - L + s := by
        rw [Nat.add_mod, ← hrX, Nat.mod_eq_of_lt
          (show A + s < n by dsimp [A]; omega)]
        have heq : A + s + r = n + (r - L + s) := by
          dsimp [A]
          omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt htlt]
      omega
    have hpostBase (s : ℕ) (hs : s < J) :
        ¬n ∣ A + L + 1 + s := by
      rw [hAL]
      intro hd
      have hdiff : n ∣ (n + (1 + s)) - n :=
        Nat.dvd_sub (by simpa [add_assoc] using hd) (dvd_refl n)
      have heq : (n + (1 + s)) - n = 1 + s := by omega
      rw [heq] at hdiff
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + s) hdiff
      omega
    have hpostShift (s : ℕ) (hs : s < J) :
        ¬n ∣ A + L + 1 + s + X := by
      intro hd
      have hmod0 := Nat.mod_eq_zero_of_dvd hd
      have htpos : 0 < r + 1 + s := by omega
      have htlt : r + 1 + s < n := by omega
      have hmod : (A + L + 1 + s + X) % n = r + 1 + s := by
        rw [hAL, Nat.add_mod, ← hrX]
        have hbaseMod : (n + 1 + s) % n = 1 + s := by
          rw [show n + 1 + s = n + (1 + s) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hbaseMod, show 1 + s + r = r + 1 + s by omega,
          Nat.mod_eq_of_lt htlt]
      omega
    have hcenterShift : ¬n ∣ n + X := by
      intro hd
      have hmod0 := Nat.mod_eq_zero_of_dvd hd
      have hmod : (n + X) % n = r := by
        rw [Nat.add_mod_left, ← hrX]
      omega
    refine ⟨A, X, ?_, ⟨u, rfl⟩, hXbound, ?_, ?_, ?_⟩
    · dsimp [A]
      omega
    · intro s hs
      rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpreShift s hs),
        dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpreBase s hs)]
    · rw [hAL, dyadicChainCoeff_at_root n R hn hR,
        dyadicChainCoeff_eq_zero_of_not_dvd n R _ hcenterShift]
      norm_num
    · intro s hs
      rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpostShift s hs),
        dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpostBase s hs)]

end Research


/-!
# Compatible two-window sieving outside a finite distinguished position block
-/

namespace Research

open scoped BigOperators

/-- Coefficient contribution from an arbitrary finite set of selected
positions. -/
def selectedPositionFinsetCoeff
    (n : ℕ → ℕ) (B : Finset ℕ) (m : ℕ) : ℤ :=
  ∑ k ∈ B, fibLambertCoeff (n k) m

/-- Aggregate equality on a finite block plus componentwise equality outside
it implies equality of the full coefficient. -/
theorem selectedFibLambertCoeff_eq_of_finsetBlock_eq
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (B : Finset ℕ) (H a b : ℕ)
    (hBH : ∀ k ∈ B, k < H)
    (hblock : selectedPositionFinsetCoeff n B a =
      selectedPositionFinsetCoeff n B b)
    (hout : ∀ k, k ∉ B →
      fibLambertCoeff (n k) a = fibLambertCoeff (n k) b) :
    selectedFibLambertCoeff n a = selectedFibLambertCoeff n b := by
  let Q := max (max a b) H
  have haQ : a ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbQ : b ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hHQ : H ≤ Q := le_max_right _ _
  have hBsub : B ⊆ Finset.range Q := by
    intro k hk
    exact Finset.mem_range.mpr ((hBH k hk).trans_le hHQ)
  rw [← prefixFibLambertCoeff_eq_selected n hpos hmono haQ,
    ← prefixFibLambertCoeff_eq_selected n hpos hmono hbQ]
  unfold prefixFibLambertCoeff
  have houtsum :
      (∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) a) =
        ∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) b := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hout k (Finset.mem_sdiff.mp hk).2
  have hsplitA := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) a) hBsub
  have hsplitB := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) b) hBsub
  unfold selectedPositionFinsetCoeff at hblock
  omega

/-- Aggregate inequality on a finite block plus componentwise equality outside
it implies inequality of the full coefficient. -/
theorem selectedFibLambertCoeff_ne_of_finsetBlock_ne
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (B : Finset ℕ) (H a b : ℕ)
    (hBH : ∀ k ∈ B, k < H)
    (hblock : selectedPositionFinsetCoeff n B a ≠
      selectedPositionFinsetCoeff n B b)
    (hout : ∀ k, k ∉ B →
      fibLambertCoeff (n k) a = fibLambertCoeff (n k) b) :
    selectedFibLambertCoeff n a ≠ selectedFibLambertCoeff n b := by
  intro heq
  apply hblock
  let Q := max (max a b) H
  have haQ : a ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbQ : b ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hHQ : H ≤ Q := le_max_right _ _
  have hBsub : B ⊆ Finset.range Q := by
    intro k hk
    exact Finset.mem_range.mpr ((hBH k hk).trans_le hHQ)
  have heq' : prefixFibLambertCoeff n Q a =
      prefixFibLambertCoeff n Q b := by
    rw [prefixFibLambertCoeff_eq_selected n hpos hmono haQ,
      prefixFibLambertCoeff_eq_selected n hpos hmono hbQ]
    exact heq
  unfold prefixFibLambertCoeff at heq'
  have houtsum :
      (∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) a) =
        ∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) b := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hout k (Finset.mem_sdiff.mp hk).2
  have hsplitA := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) a) hBsub
  have hsplitB := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) b) hBsub
  unfold selectedPositionFinsetCoeff
  omega

/-- Two-window conditions whose selected position is outside the distinguished
finite block. -/
def outsideTwoWindowConditions
    (K H W : ℕ) (B : Finset ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (twoWindowConditions K H W).filter fun u => u.1.1 ∉ B

/-- Soluble outside-block conditions. -/
def compatibleOutsideTwoWindowConditions
    (n : ℕ → ℕ) (K H W A X p : ℕ) (B : Finset ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  (outsideTwoWindowConditions K H W B).filter fun u =>
    (twoWindowModulus n u).gcd p ∣ twoWindowOffset A X u

/-- Exact compatible budget after exempting the distinguished block. -/
def compatibleOutsideTwoWindowSieveBudget
    (n : ℕ → ℕ) (K H W A X p R : ℕ) (B : Finset ℕ) : ℕ :=
  ∑ u ∈ compatibleOutsideTwoWindowConditions n K H W A X p B,
    (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1)

/-- Compatible sieving outside a finite block. -/
theorem exists_two_windows_avoiding_outside_block_compatible
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H W A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (_hKH : K < H)
    (hbudget : compatibleOutsideTwoWindowSieveBudget
      n K H W A X p R B < R)
    (hcut : A + p * R + X + W < n H) :
    ∃ t < R, ∀ j, K < j → j ∉ B → ∀ s < W,
      (¬n j ∣ A + p * t + s) ∧
      (¬n j ∣ A + p * t + s + X) := by
  classical
  let I := outsideTwoWindowConditions K H W B
  let a := twoWindowOffset A X
  let q := twoWindowModulus n
  have hqI : ∀ u ∈ I, 0 < q u := by
    intro u hu
    exact hpos u.1.1
  have hbudget' :
      (∑ u ∈ I.filter (fun u => (q u).gcd p ∣ a u),
        (R / (q u / (q u).gcd p) + 1)) < R := by
    simpa [I, a, q, compatibleOutsideTwoWindowSieveBudget,
      compatibleOutsideTwoWindowConditions] using hbudget
  obtain ⟨t, htR, hav⟩ :=
    exists_avoiding_linear_divisibility_compatible I a q p R hqI hbudget'
  refine ⟨t, htR, ?_⟩
  intro j hKj hjB s hsW
  by_cases hjH : j < H
  · have hjI : j ∈ laterPositionRange K H := by
      simp [laterPositionRange, hjH, hKj]
    have hsI : s ∈ Finset.range W := Finset.mem_range.mpr hsW
    have hleft := hav ((j, s), false) (by
      simp [I, outsideTwoWindowConditions, twoWindowConditions,
        hjI, hsI, hjB])
    have hright := hav ((j, s), true) (by
      simp [I, outsideTwoWindowConditions, twoWindowConditions,
        hjI, hsI, hjB])
    dsimp [a, q, twoWindowOffset, twoWindowModulus] at hleft hright
    constructor
    · simpa [add_assoc, add_comm, add_left_comm] using hleft
    · simpa [add_assoc, add_comm, add_left_comm] using hright
  · have hHj : H ≤ j := by omega
    have hnHj : n H ≤ n j := hmono.monotone hHj
    have hleftPos : 0 < A + p * t + s := by omega
    have hrightPos : 0 < A + p * t + s + X := by omega
    have hpt : p * t ≤ p * R :=
      Nat.mul_le_mul_left p (Nat.le_of_lt htR)
    have hleftLt : A + p * t + s < n H := by omega
    have hrightLt : A + p * t + s + X < n H := by omega
    constructor
    · intro hdvd
      have hle := Nat.le_of_dvd hleftPos hdvd
      omega
    · intro hdvd
      have hle := Nat.le_of_dvd hrightPos hdvd
      omega

/-- A finite block whose component periods divide `p` is invariant under every
translation by `p*t`. -/
theorem selectedPositionFinsetCoeff_add_period_mul
    (n : ℕ → ℕ) (B : Finset ℕ) (p m t : ℕ)
    (hperiod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p) :
    selectedPositionFinsetCoeff n B (m + p * t) =
      selectedPositionFinsetCoeff n B m := by
  unfold selectedPositionFinsetCoeff
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨z, hz⟩ := hperiod k hk
  have hp := fibLambertCoeff_add_period_mul_minimal (n k) m (z * t)
  simpa [hz, mul_assoc, mul_comm, mul_left_comm] using hp

/-- The outside-block compatible sieve transports an aggregate target pattern
to a genuine full-word sandwiched mismatch. -/
theorem exists_sandwiched_mismatch_of_finsetBlock_compatibleSieve
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H L J A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (hKH : K < H)
    (hKB : K ∈ B) (hBupper : ∀ k ∈ B, k < H)
    (hprefix : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (hblockPeriod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p)
    (htargetPre : ∀ s < L,
      selectedPositionFinsetCoeff n B (A + s + X) =
        selectedPositionFinsetCoeff n B (A + s))
    (htarget : selectedPositionFinsetCoeff n B (A + L + X) ≠
      selectedPositionFinsetCoeff n B (A + L))
    (htargetPost : ∀ s < J,
      selectedPositionFinsetCoeff n B (A + L + 1 + s + X) =
        selectedPositionFinsetCoeff n B (A + L + 1 + s))
    (hbudget : compatibleOutsideTwoWindowSieveBudget n K H
      (L + 1 + J) A X p R B < R)
    (hcut : A + p * R + X + (L + 1 + J) < n H) :
    ∃ t < R,
      let N := A + p * t
      (∀ s < L, selectedFibLambertCoeff n (N + s + X) =
        selectedFibLambertCoeff n (N + s)) ∧
      selectedFibLambertCoeff n (N + L + X) ≠
        selectedFibLambertCoeff n (N + L) ∧
      (∀ s < J, selectedFibLambertCoeff n (N + L + 1 + s + X) =
        selectedFibLambertCoeff n (N + L + 1 + s)) := by
  obtain ⟨t, htR, hav⟩ :=
    exists_two_windows_avoiding_outside_block_compatible
      n hpos hmono K H (L + 1 + J) A X p R B
        hA hKH hbudget hcut
  let N := A + p * t
  have htransport (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u) =
        selectedPositionFinsetCoeff n B (A + u) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have htransportX (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u + X) =
        selectedPositionFinsetCoeff n B (A + u + X) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u + X) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have hout (u : ℕ) (hu : u < L + 1 + J) (k : ℕ) (hkB : k ∉ B) :
      fibLambertCoeff (n k) (N + u + X) =
        fibLambertCoeff (n k) (N + u) := by
    by_cases hkK : k < K
    · exact prefix_component_eq_of_minimal_period n K X hprefix k hkK
    · have hKle : K ≤ k := by omega
      have hkNe : k ≠ K := fun heq => hkB (heq ▸ hKB)
      have hKk : K < k := lt_of_le_of_ne hKle (Ne.symm hkNe)
      have hz := hav k hKk hkB u hu
      rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.2,
        fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.1]
  refine ⟨t, htR, ?_, ?_, ?_⟩
  · intro s hs
    apply selectedFibLambertCoeff_eq_of_finsetBlock_eq
      n hpos hmono B H _ _ hBupper
    · rw [htransportX, htransport]
      exact htargetPre s hs
    · exact hout s (by omega)
  · apply selectedFibLambertCoeff_ne_of_finsetBlock_ne
      n hpos hmono B H _ _ hBupper
    · rw [htransportX, htransport]
      exact htarget
    · exact hout L (by omega)
  · intro s hs
    let u := L + 1 + s
    have hcore : selectedFibLambertCoeff n (N + u + X) =
        selectedFibLambertCoeff n (N + u) := by
      apply selectedFibLambertCoeff_eq_of_finsetBlock_eq
        n hpos hmono B H _ _ hBupper
      · have hx := htransportX u
        have hb := htransport u
        calc
          selectedPositionFinsetCoeff n B (N + u + X) =
              selectedPositionFinsetCoeff n B (A + u + X) := hx
          _ = selectedPositionFinsetCoeff n B (A + u) := by
            simpa [u, add_assoc] using htargetPost s hs
          _ = selectedPositionFinsetCoeff n B (N + u) := hb.symm
      · exact hout u (by dsimp [u]; omega)
    simpa [N, u, add_assoc] using hcore

end Research


/-!
# Maximal finite selected dyadic chains in the bounded-order branch
-/

namespace Research

/-- Exact two-adic order after multiplication by a power of two. -/
theorem twoAdicOrder_mul_two_pow
    (x s : ℕ) (hx : 0 < x) :
    twoAdicOrder (x * 2 ^ s) = twoAdicOrder x + s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ]
      have heq : x * (2 ^ s * 2) = 2 * (x * 2 ^ s) := by ring
      rw [heq, twoAdicOrder_two_mul (x * 2 ^ s) (by positivity), ih]
      omega

/-- From any selected root in a bounded-order sequence, take all consecutive
selected dyadic levels until the first missing level.  This yields a nonempty
finite strictly increasing position family, and the next doubled value is not
selected anywhere. -/
theorem exists_maximal_selected_dyadic_chain
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V)
    (K : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∃ pos : Fin R → ℕ,
      StrictMono pos ∧
      (∀ h0 : 0 < R, pos ⟨0, h0⟩ = K) ∧
      (∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ)) ∧
      ¬∃ k : ℕ, n k = n K * 2 ^ R := by
  classical
  let Missing : ℕ → Prop := fun s => ¬∃ k : ℕ, n k = n K * 2 ^ s
  have hmissing : ∃ s, Missing s := by
    refine ⟨V + 1, ?_⟩
    rintro ⟨k, hk⟩
    have hbound := hV k
    rw [hk, twoAdicOrder_mul_two_pow (n K) (V + 1) (hpos K)] at hbound
    omega
  let R := Nat.find hmissing
  have hRmissing : Missing R := Nat.find_spec hmissing
  have hRpos : 0 < R := by
    by_contra hnot
    have hR0 : R = 0 := by omega
    apply hRmissing
    exact ⟨K, by simp [hR0]⟩
  have hselected : ∀ j : Fin R,
      ∃ k : ℕ, n k = n K * 2 ^ (j : ℕ) := by
    intro j
    have hnotMissing : ¬Missing (j : ℕ) :=
      Nat.find_min hmissing j.isLt
    exact not_not.mp hnotMissing
  choose pos hposValue using hselected
  have hposMono : StrictMono pos := by
    intro a b hab
    apply (hmono.lt_iff_lt).mp
    rw [hposValue a, hposValue b]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by omega : 1 < 2) hab) (hpos K)
  have hposZero : ∀ h0 : 0 < R, pos ⟨0, h0⟩ = K := by
    intro h0
    apply hmono.injective
    rw [hposValue]
    simp
  exact ⟨R, hRpos, pos, hposMono, hposZero, hposValue, hRmissing⟩

/-- Genuinely new roots occur arbitrarily late, and each can be enlarged to
its maximal finite selected doubling chain. -/
theorem exists_new_root_maximal_selected_dyadic_chain_after
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V)
    (B : ℕ) :
    ∃ K, B < K ∧
      ¬fibLambertPeriod (n K) ∣ sharpPrefixPeriod n K ∧
      ∃ R : ℕ, 0 < R ∧ ∃ pos : Fin R → ℕ,
        StrictMono pos ∧
        (∀ h0 : 0 < R, pos ⟨0, h0⟩ = K) ∧
        (∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ)) ∧
        ¬∃ k : ℕ, n k = n K * 2 ^ R := by
  obtain ⟨K, hBK, hnew⟩ := exists_new_sharpPeriod_after n hpos hmono B
  obtain ⟨R, hR, pos, hposMono, hposZero, hvalues, hmissing⟩ :=
    exists_maximal_selected_dyadic_chain n hpos hmono V hV K
  exact ⟨K, hBK, hnew, R, hR, pos, hposMono,
    hposZero, hvalues, hmissing⟩

end Research

/-!
# Protected two-window sieving outside a finite distinguished position block
-/

namespace Research

/-- Protected-center version of the compatible two-window sieve after all
conditions belonging to a finite distinguished position block have been
removed. -/
theorem exists_two_windows_avoiding_outside_block_protected
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H W A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (_hKH : K < H)
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O =
      compatibleOutsideTwoWindowConditions n K H W A X p B)
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p R).card)
    (hcut : A + p * R + X + W < n H) :
    ∃ t < R, ∀ j, K < j → j ∉ B → ∀ s < W,
      (¬ n j ∣ A + p * t + s) ∧
      (¬ n j ∣ A + p * t + s + X) := by
  classical
  let I := outsideTwoWindowConditions K H W B
  let a := twoWindowOffset A X
  let q := twoWindowModulus n
  have hq : ∀ u ∈ O, 0 < q u := by
    intro u _
    exact hpos u.1.1
  have hbudget' :
      (∑ u ∈ O, (R / (q u / (q u).gcd p) + 1)) <
        (protectedCandidates C a q p R).card := by
    simpa [a, q] using hbudget
  obtain ⟨t, htR, hC, hO⟩ :=
    exists_avoiding_with_protected_centers C O a q p R hq hbudget'
  have havI : ∀ u ∈ I, ¬ q u ∣ a u + p * t := by
    intro u hu
    by_cases hc : (q u).gcd p ∣ a u
    · have huComp :
          u ∈ compatibleOutsideTwoWindowConditions n K H W A X p B := by
        exact Finset.mem_filter.mpr ⟨hu, hc⟩
      have huUnion : u ∈ C ∪ O := by
        rw [hpartition]
        exact huComp
      rcases Finset.mem_union.mp huUnion with huC | huO
      · exact hC u huC
      · exact hO u huO
    · intro hdvd
      exact hc (gcd_dvd_offset_of_dvd_add_mul (a u) p (q u) t hdvd)
  refine ⟨t, htR, ?_⟩
  intro j hKj hjB s hsW
  by_cases hjH : j < H
  · have hjI : j ∈ laterPositionRange K H := by
      simp [laterPositionRange, hjH, hKj]
    have hsI : s ∈ Finset.range W := Finset.mem_range.mpr hsW
    have hleft := havI ((j, s), false) (by
      simp [I, outsideTwoWindowConditions, twoWindowConditions,
        hjI, hsI, hjB])
    have hright := havI ((j, s), true) (by
      simp [I, outsideTwoWindowConditions, twoWindowConditions,
        hjI, hsI, hjB])
    dsimp [a, q, twoWindowOffset, twoWindowModulus] at hleft hright
    constructor
    · simpa [add_assoc, add_comm, add_left_comm] using hleft
    · simpa [add_assoc, add_comm, add_left_comm] using hright
  · have hHj : H ≤ j := by omega
    have hnHj : n H ≤ n j := hmono.monotone hHj
    have hleftPos : 0 < A + p * t + s := by omega
    have hrightPos : 0 < A + p * t + s + X := by omega
    have hpt : p * t ≤ p * R :=
      Nat.mul_le_mul_left p (Nat.le_of_lt htR)
    have hleftLt : A + p * t + s < n H := by omega
    have hrightLt : A + p * t + s + X < n H := by omega
    constructor
    · intro hdvd
      have hle := Nat.le_of_dvd hleftPos hdvd
      omega
    · intro hdvd
      have hle := Nat.le_of_dvd hrightPos hdvd
      omega

/-- The outside-block protected sieve transports an aggregate finite-block
pattern to a genuine full Lambert-coefficient sandwiched mismatch. -/
theorem exists_sandwiched_mismatch_of_finsetBlock_protectedSieve
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H L J A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (hKH : K < H)
    (hKB : K ∈ B) (hBupper : ∀ k ∈ B, k < H)
    (hprefix : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (hblockPeriod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p)
    (htargetPre : ∀ s < L,
      selectedPositionFinsetCoeff n B (A + s + X) =
        selectedPositionFinsetCoeff n B (A + s))
    (htarget : selectedPositionFinsetCoeff n B (A + L + X) ≠
      selectedPositionFinsetCoeff n B (A + L))
    (htargetPost : ∀ s < J,
      selectedPositionFinsetCoeff n B (A + L + 1 + s + X) =
        selectedPositionFinsetCoeff n B (A + L + 1 + s))
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O = compatibleOutsideTwoWindowConditions n K H
      (L + 1 + J) A X p B)
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p R).card)
    (hcut : A + p * R + X + (L + 1 + J) < n H) :
    ∃ t < R,
      let N := A + p * t
      (∀ s < L, selectedFibLambertCoeff n (N + s + X) =
        selectedFibLambertCoeff n (N + s)) ∧
      selectedFibLambertCoeff n (N + L + X) ≠
        selectedFibLambertCoeff n (N + L) ∧
      (∀ s < J, selectedFibLambertCoeff n (N + L + 1 + s + X) =
        selectedFibLambertCoeff n (N + L + 1 + s)) := by
  obtain ⟨t, htR, hav⟩ :=
    exists_two_windows_avoiding_outside_block_protected
      n hpos hmono K H (L + 1 + J) A X p R B hA hKH
        C O hpartition hbudget hcut
  let N := A + p * t
  have htransport (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u) =
        selectedPositionFinsetCoeff n B (A + u) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have htransportX (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u + X) =
        selectedPositionFinsetCoeff n B (A + u + X) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u + X) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have hout (u : ℕ) (hu : u < L + 1 + J) (k : ℕ) (hkB : k ∉ B) :
      fibLambertCoeff (n k) (N + u + X) =
        fibLambertCoeff (n k) (N + u) := by
    by_cases hkK : k < K
    · exact prefix_component_eq_of_minimal_period n K X hprefix k hkK
    · have hKle : K ≤ k := by omega
      have hkNe : k ≠ K := fun heq => hkB (heq ▸ hKB)
      have hKk : K < k := lt_of_le_of_ne hKle (Ne.symm hkNe)
      have hz := hav k hKk hkB u hu
      rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.2,
        fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.1]
  refine ⟨t, htR, ?_, ?_, ?_⟩
  · intro s hs
    apply selectedFibLambertCoeff_eq_of_finsetBlock_eq
      n hpos hmono B H _ _ hBupper
    · rw [htransportX, htransport]
      exact htargetPre s hs
    · exact hout s (by omega)
  · apply selectedFibLambertCoeff_ne_of_finsetBlock_ne
      n hpos hmono B H _ _ hBupper
    · rw [htransportX, htransport]
      exact htarget
    · exact hout L (by omega)
  · intro s hs
    let u := L + 1 + s
    have hcore : selectedFibLambertCoeff n (N + u + X) =
        selectedFibLambertCoeff n (N + u) := by
      apply selectedFibLambertCoeff_eq_of_finsetBlock_eq
        n hpos hmono B H _ _ hBupper
      · have hx := htransportX u
        have hb := htransport u
        calc
          selectedPositionFinsetCoeff n B (N + u + X) =
              selectedPositionFinsetCoeff n B (A + u + X) := hx
          _ = selectedPositionFinsetCoeff n B (A + u) := by
            simpa [u, add_assoc] using htargetPost s hs
          _ = selectedPositionFinsetCoeff n B (N + u) := hb.symm
      · exact hout u (by dsimp [u]; omega)
    simpa [N, u, add_assoc] using hcore

end Research

/-!
# Protected finite-block sieve gate for an arbitrary quadratic total pair
-/

namespace Research

open Real goldenRatio

/-- The protected outside-block sieve, an aggregate finite-block target pattern,
and the quadratic norm bounds together contradict any fixed scaled golden
principal/conjugate pair. -/
theorem finsetBlock_protected_sandwiched_mismatch_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (K H L J A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (hKH : K < H)
    (hKB : K ∈ B) (hBupper : ∀ k ∈ B, k < H)
    (hprefix : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (hblockPeriod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p)
    (htargetPre : ∀ s < L,
      selectedPositionFinsetCoeff n B (A + s + X) =
        selectedPositionFinsetCoeff n B (A + s))
    (htarget : selectedPositionFinsetCoeff n B (A + L + X) ≠
      selectedPositionFinsetCoeff n B (A + L))
    (htargetPost : ∀ s < J,
      selectedPositionFinsetCoeff n B (A + L + 1 + s + X) =
        selectedPositionFinsetCoeff n B (A + L + 1 + s))
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O = compatibleOutsideTwoWindowConditions n K H
      (L + 1 + J) A X p B)
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p R).card)
    (hcut : A + p * R + X + (L + 1 + J) < n H)
    (hsmallPost : ∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ (J + 1) *
        (indexCountTailBound n (N + L + 1 + J) +
          indexCountTailBound n (N + X + L + 1 + J)) < 1)
    (hsmallPre : ∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  obtain ⟨t, htR, hpat⟩ :=
    exists_sandwiched_mismatch_of_finsetBlock_protectedSieve
      n hpos hmono K H L J A X p R B hA hKH hKB hBupper
        hprefix hblockPeriod htargetPre htarget htargetPost
        C O hpartition hbudget hcut
  let N := A + p * t
  apply selected_sandwiched_mismatch_pair_obstruction
    n hpos hmono qden hqden T Tconj hsum htotal N (N + X) L J
  · intro s hs
    simpa [N, add_assoc, add_comm, add_left_comm] using (hpat.1 s hs).symm
  · simpa [N, add_assoc, add_comm, add_left_comm] using ne_comm.mp hpat.2.1
  · intro s hs
    simpa [N, add_assoc, add_comm, add_left_comm] using (hpat.2.2 s hs).symm
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPost t htR
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPre t htR

/-- Uniform cutoff norm bounds for the finite-block gate with an arbitrary
positive progression period. -/
theorem uniform_finsetBlock_protected_pair_norm_bounds_of_cutoff
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (Tconj : ℝ)
    (H L J A X p R : ℕ) (hp : 0 < p)
    (hcut : A + p * R + X + (L + 1 + J) < n H)
    (hpostCap :
      (φ⁻¹) ^ (J + 1) * (2 * cutoffTailCap H) < 1)
    (hpreCap :
      (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    (∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ (J + 1) *
        (indexCountTailBound n (N + L + 1 + J) +
          indexCountTailBound n (N + X + L + 1 + J)) < 1) ∧
    (∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) := by
  have htailCapNonneg := cutoffTailCap_nonneg H
  have hconjCapNonneg := cutoffConjugateCap_nonneg Tconj H
  constructor
  · intro t ht
    let N := A + p * t
    have hpt : p * t < p * R := (Nat.mul_lt_mul_left hp).mpr ht
    have hx₁ : N + L + 1 + J < n H := by dsimp [N]; omega
    have hx₂ : N + X + L + 1 + J < n H := by dsimp [N]; omega
    have hb₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₁
    have hb₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₂
    calc
      (φ⁻¹) ^ (J + 1) *
          (indexCountTailBound n (N + L + 1 + J) +
            indexCountTailBound n (N + X + L + 1 + J)) ≤
        (φ⁻¹) ^ (J + 1) * (2 * cutoffTailCap H) := by
          gcongr
          linarith
      _ < 1 := hpostCap
  · intro t ht
    let N := A + p * t
    have hpt : p * t < p * R := (Nat.mul_lt_mul_left hp).mpr ht
    have hxN : N < n H := by dsimp [N]; omega
    have hxNX : N + X < n H := by dsimp [N]; omega
    have hxL : N + L < n H := by dsimp [N]; omega
    have hxXL : N + X + L < n H := by dsimp [N]; omega
    have ht₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxL
    have ht₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxXL
    have hc₁ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxN
    have hc₂ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxNX
    have htailSum :
        indexCountTailBound n (N + L) +
          indexCountTailBound n (N + X + L) ≤ 2 * cutoffTailCap H := by
      linarith
    have hconjSum :
        indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X) ≤
        2 * cutoffConjugateCap Tconj H := by
      linarith
    have hconjSumNonneg : 0 ≤
        indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X) := by
      unfold indexCountConjugateBound
      have hden : 0 < 1 - φ⁻¹ := sub_pos.mpr
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
      positivity
    have hfirstNonneg : 0 ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) := by positivity
    calc
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (N + X + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj (N + X)) ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (indexCountConjugateBound n Tconj N +
            indexCountConjugateBound n Tconj (N + X)) := by
          gcongr
      _ ≤ (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (2 * cutoffConjugateCap Tconj H) :=
        mul_le_mul_of_nonneg_left hconjSum hfirstNonneg
      _ < (((qden : ℕ) : ℝ)⁻¹) ^ 2 := hpreCap

end Research

/-!
# Realizing a selected dyadic chain as a finite position block
-/

namespace Research

/-- The finite selected-position image of a parametrized dyadic chain. -/
def dyadicChainPositionBlock
    {R : ℕ} (pos : Fin R → ℕ) : Finset ℕ :=
  Finset.univ.image pos

/-- Summing over the position image gives exactly the abstract dyadic-chain
coefficient. -/
theorem selectedPositionFinsetCoeff_dyadicChainPositionBlock
    (n : ℕ → ℕ) (K R m : ℕ) (pos : Fin R → ℕ)
    (hposMono : StrictMono pos)
    (hvalues : ∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ)) :
    selectedPositionFinsetCoeff n (dyadicChainPositionBlock pos) m =
      dyadicChainCoeff (n K) R m := by
  classical
  unfold selectedPositionFinsetCoeff dyadicChainPositionBlock dyadicChainCoeff
  rw [Finset.sum_image hposMono.injective.injOn]
  calc
    (∑ j : Fin R, fibLambertCoeff (n (pos j)) m) =
        ∑ j : Fin R, fibLambertCoeff (n K * 2 ^ (j : ℕ)) m := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hvalues j]
    _ = ∑ j ∈ Finset.range R, fibLambertCoeff (n K * 2 ^ j) m :=
      Fin.sum_univ_eq_sum_range
        (fun j => fibLambertCoeff (n K * 2 ^ j) m) R

/-- The root position belongs to the chain block. -/
theorem root_mem_dyadicChainPositionBlock
    (K R : ℕ) (pos : Fin R → ℕ) (hR : 0 < R)
    (hzero : pos ⟨0, hR⟩ = K) :
    K ∈ dyadicChainPositionBlock pos := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨⟨0, hR⟩, Finset.mem_univ _, hzero⟩

/-- Every position in the image lies below any common upper cutoff for the
parametrizing positions. -/
theorem dyadicChainPositionBlock_bounded
    {R H : ℕ} (pos : Fin R → ℕ)
    (hupper : ∀ j : Fin R, pos j < H) :
    ∀ k ∈ dyadicChainPositionBlock pos, k < H := by
  classical
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
  exact hupper j

/-- Every displayed dyadic level is represented in the position block. -/
theorem dyadicChain_position_mem_block
    (n : ℕ → ℕ) (hmono : StrictMono n)
    (K R s k : ℕ) (pos : Fin R → ℕ)
    (hvalues : ∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ))
    (hs : s < R) (hk : n k = n K * 2 ^ s) :
    k ∈ dyadicChainPositionBlock pos := by
  classical
  have heq : k = pos ⟨s, hs⟩ := by
    apply hmono.injective
    rw [hk, hvalues]
  rw [heq]
  apply Finset.mem_image.mpr
  exact ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩

/-- In a maximal nonempty chain, an exact selected double is either the second
block member or is absent when the chain has length one. Thus every selected
exact double of the root belongs to the distinguished block. -/
theorem double_position_mem_maximal_dyadicChainPositionBlock
    (n : ℕ → ℕ) (hmono : StrictMono n)
    (K R k : ℕ) (pos : Fin R → ℕ)
    (hvalues : ∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ))
    (hmissing : ¬∃ j : ℕ, n j = n K * 2 ^ R)
    (hk : n k = 2 * n K) :
    k ∈ dyadicChainPositionBlock pos := by
  have hRtwo : 2 ≤ R := by
    by_contra hnot
    have hRle : R ≤ 1 := by omega
    have hRpos : 0 < R := by
      by_contra hzero
      have hR0 : R = 0 := by omega
      apply hmissing
      exact ⟨K, by simp [hR0]⟩
    have hR1 : R = 1 := by omega
    apply hmissing
    refine ⟨k, ?_⟩
    simpa [hR1, mul_comm] using hk
  apply dyadicChain_position_mem_block n hmono K R 1 k pos
    hvalues (by omega)
  simpa [mul_comm] using hk

/-- Every sharp component period in the chain divides the explicit common
period `4 * (n_K * 2^R)`. -/
theorem dyadicChainPositionBlock_period_dvd_endpoint_four
    (n : ℕ → ℕ) (K R : ℕ) (pos : Fin R → ℕ)
    (hvalues : ∀ j : Fin R, n (pos j) = n K * 2 ^ (j : ℕ)) :
    ∀ k ∈ dyadicChainPositionBlock pos,
      fibLambertPeriod (n k) ∣ 4 * (n K * 2 ^ R) := by
  classical
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
  rw [hvalues]
  have hlevel : n K * 2 ^ (j : ℕ) ∣ n K * 2 ^ R := by
    exact Nat.mul_dvd_mul_left (n K)
      (Nat.pow_dvd_pow 2 (Nat.le_of_lt j.isLt))
  have hfour : 4 * (n K * 2 ^ (j : ℕ)) ∣ 4 * (n K * 2 ^ R) :=
    Nat.mul_dvd_mul_left 4 hlevel
  apply dvd_trans _ hfour
  unfold fibLambertPeriod
  split_ifs
  · exact ⟨2, by ring⟩
  · exact dvd_rfl

end Research

/-!
# Near-half protected centers outside a finite distinguished position block
-/

namespace Research

open scoped BigOperators

/-- The two aligned near-half center families after deleting every condition
whose selected position belongs to the distinguished finite block. -/
def nearHalfOutsideBlockCenterConditions
    (n : ℕ → ℕ) (K H W A X p L sR : ℕ) (B : Finset ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  (nearHalfCenterConditions n K H W A X p L sR).filter fun u =>
    u.1.1 ∉ B

/-- All remaining compatible outside-block conditions. -/
def nearHalfOutsideBlockOffCenterConditions
    (n : ℕ → ℕ) (K H W A X p L sR : ℕ) (B : Finset ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  compatibleOutsideTwoWindowConditions n K H W A X p B \
    nearHalfOutsideBlockCenterConditions n K H W A X p L sR B

/-- Reduced moduli represented by the outside-block aligned centers. -/
def nearHalfOutsideBlockCenterReducedModuli
    (n : ℕ → ℕ) (K H W A X p L sR : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (nearHalfOutsideBlockCenterConditions n K H W A X p L sR B).image fun u =>
    twoWindowModulus n u / (twoWindowModulus n u).gcd p

/-- The displayed center/off-center families partition exactly the compatible
conditions outside the distinguished block. -/
theorem nearHalfOutsideBlock_partition
    (n : ℕ → ℕ) (K H W A X p L sR : ℕ) (B : Finset ℕ) :
    nearHalfOutsideBlockCenterConditions n K H W A X p L sR B ∪
      nearHalfOutsideBlockOffCenterConditions n K H W A X p L sR B =
    compatibleOutsideTwoWindowConditions n K H W A X p B := by
  classical
  apply Finset.union_sdiff_of_subset
  intro u hu
  have huOld := (Finset.mem_filter.mp hu).1
  have huNotB := (Finset.mem_filter.mp hu).2
  have huCompat := (Finset.mem_filter.mp huOld).1
  have huBase := (Finset.mem_filter.mp huCompat).1
  have huSol := (Finset.mem_filter.mp huCompat).2
  apply Finset.mem_filter.mpr
  refine ⟨?_, huSol⟩
  exact Finset.mem_filter.mpr ⟨huBase, huNotB⟩

/-- Once exact doubles outside the block are absent, filtering the block from
both aligned center families retains the same scaled polynomial protected
count as the one-target theorem. -/
theorem exists_exact_scaled_polynomially_many_nearHalf_outsideBlock_candidates
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H L J X r v : ℕ) (B : Finset ℕ) (_hKH : K < H)
    (hL : L < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + L)
    (_hsRWindow : n K + L - r < L + 1 + J)
    (hnoDoubleOutside : ∀ j, K < j → j < H → j ∉ B →
      n j ≠ 2 * n K) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let C := nearHalfOutsideBlockCenterConditions
      n K H W A X p L sR B
    let Q := nearHalfOutsideBlockCenterReducedModuli
      n K H W A X p L sR B
    let S := centerPrimeFactors Q
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p (T * M)).card := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let C := nearHalfOutsideBlockCenterConditions
    n K H W A X p L sR B
  let Q := nearHalfOutsideBlockCenterReducedModuli
    n K H W A X p L sR B
  have hn := hpos K
  have hcenterLeft : A + L = n K := by dsimp [A]; omega
  have hvOdd : Odd (v + 1) := by
    obtain ⟨z, hz⟩ := hv
    exact ⟨z, by omega⟩
  have hcenterRight : A + sR + X = 2 * n K * (v + 1) := by
    have hsrr : sR + r = n K + L := by dsimp [sR]; omega
    rw [hX]
    calc
      A + sR + (r + 2 * n K * v) =
          2 * n K + 2 * n K * v := by
        dsimp [A]
        omega
      _ = 2 * n K * (v + 1) := by ring
  have hQdata : ∀ q ∈ Q, Odd q ∧ 3 ≤ q := by
    intro q hqQ
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hqQ
    have huOldC := (Finset.mem_filter.mp huC).1
    have huNotB := (Finset.mem_filter.mp huC).2
    have huCompat := (Finset.mem_filter.mp huOldC).1
    have huCenter := (Finset.mem_filter.mp huOldC).2
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huComp := (Finset.mem_filter.mp huCompat).2
    have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
    have hjData := Finset.mem_filter.mp huPair.1
    have hjH := Finset.mem_range.mp hjData.1
    have hKj := hjData.2
    have hnj := hpos u.1.1
    have hnlt : n K < n u.1.1 := hmono hKj
    rcases huCenter with hleft | hright
    · have hside : u.2 = false := hleft.1
      have hoff : u.1.2 = L := hleft.2
      have hcompLeft : (n u.1.1).gcd (4 * n K) ∣ n K := by
        simpa [twoWindowModulus, twoWindowOffset, p, A,
          hside, hoff, hcenterLeft] using huComp
      exact left_center_reduced_odd_ge_three
        (n u.1.1) (n K) hnj hn hnlt hcompLeft
    · have hside : u.2 = true := hright.1
      have hoff : u.1.2 = sR := hright.2
      have hcompRight : (n u.1.1).gcd (4 * n K) ∣
          2 * n K * (v + 1) := by
        simpa [twoWindowModulus, twoWindowOffset, p, A,
          sR, hside, hoff, hcenterRight] using huComp
      have hd := right_center_reduced_odd_and_eq_one
        (n u.1.1) (n K) (v + 1) hnj hn hnlt hvOdd hcompRight
      refine ⟨hd.1, ?_⟩
      have hqpos : 0 < n u.1.1 / (n u.1.1).gcd (4 * n K) := hd.1.pos
      have hqne : n u.1.1 / (n u.1.1).gcd (4 * n K) ≠ 1 := by
        intro heq
        have heqDouble := hd.2 heq
        exact hnoDoubleOutside u.1.1 hKj hjH huNotB heqDouble
      have hqneTwo : n u.1.1 / (n u.1.1).gcd (4 * n K) ≠ 2 := by
        intro heq
        obtain ⟨z, hz⟩ := hd.1
        omega
      change 3 ≤ n u.1.1 / (n u.1.1).gcd (4 * n K)
      omega
  apply exists_exact_period_with_scaled_polynomially_many_protected_centers
    Q C (fun u => u.2) (twoWindowOffset A X) (twoWindowModulus n)
      p v
  · exact fun q hq => (hQdata q hq).2
  · exact fun q hq => (hQdata q hq).1
  · intro u huC
    have huOldC := (Finset.mem_filter.mp huC).1
    let q0 := twoWindowModulus n u /
      (twoWindowModulus n u).gcd p
    refine ⟨q0, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨u, huC, rfl⟩
    · intro t hbad
      have huCompat := (Finset.mem_filter.mp huOldC).1
      have huCenter := (Finset.mem_filter.mp huOldC).2
      have huComp := (Finset.mem_filter.mp huCompat).2
      let g := (n u.1.1).gcd (4 * n K)
      have hg : 0 < g := Nat.gcd_pos_of_pos_left (4 * n K) (hpos u.1.1)
      have hqFactor : n u.1.1 = g * q0 := by
        dsimp [g, q0, p]
        exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      rcases huCenter with hleft | hright
      · have hside : u.2 = false := hleft.1
        have hoff : u.1.2 = L := hleft.2
        have hgN : g ∣ n K := by
          simpa [g, p, twoWindowModulus, twoWindowOffset,
            A, hside, hoff, hcenterLeft] using huComp
        let u0 := n K / g
        have hnFactor : n K = g * u0 := by
          dsimp [u0]
          exact (Nat.mul_div_cancel' hgN).symm
        have hcop : q0.Coprime u0 := by
          dsimp [q0, u0, g, p]
          exact coprime_reduced_modulus_factor
            (n u.1.1) (4 * n K) (n K) (hpos u.1.1)
              hgN (by exact ⟨4, by ring⟩)
        simp only [hside, Bool.false_eq_true, ↓reduceIte]
        apply (left_center_divisibility_iff_reduced
          (n u.1.1) (n K) g q0 u0 t hg hqFactor hnFactor hcop).mp
        simpa [twoWindowModulus, twoWindowOffset, p, A,
          hside, hoff, hcenterLeft] using hbad
      · have hside : u.2 = true := hright.1
        have hoff : u.1.2 = sR := hright.2
        have hgAligned : g ∣ 2 * n K * (v + 1) := by
          simpa [g, p, twoWindowModulus, twoWindowOffset,
            A, sR, hside, hoff, hcenterRight] using huComp
        have hgTwo : g ∣ 2 * n K :=
          dvd_two_mul_of_dvd_four_mul_and_two_mul_odd
            g (n K) (v + 1) hvOdd
            (by dsimp [g]; exact Nat.gcd_dvd_right _ _) hgAligned
        let u0 := (2 * n K) / g
        have htwoFactor : 2 * n K = g * u0 := by
          dsimp [u0]
          exact (Nat.mul_div_cancel' hgTwo).symm
        have hcop : q0.Coprime u0 := by
          dsimp [q0, u0, g, p]
          exact coprime_reduced_modulus_factor
            (n u.1.1) (4 * n K) (2 * n K) (hpos u.1.1)
              hgTwo (by exact ⟨2, by ring⟩)
        simp only [hside, ite_true]
        apply (right_center_divisibility_iff_reduced
          (n u.1.1) g q0 u0 v t hg hqFactor hcop).mp
        have haligned : A + u.1.2 + X + p * t =
            g * u0 * (v + 1 + 2 * t) := by
          rw [hoff, hcenterRight, ← htwoFactor]
          dsimp [p]
          ring
        simpa [twoWindowModulus, twoWindowOffset, hside, haligned]
          using hbad

/-- Removing block positions can only decrease the off-center budget, so the
existing near-half reciprocal-index bound remains valid verbatim. -/
theorem nearHalf_outsideBlock_offCenter_budget_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H L J X r v R : ℕ) (B : Finset ℕ) (hL : L < n K)
    (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let O := nearHalfOutsideBlockOffCenterConditions
      n K H W A X p L sR B
    (∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1)) ≤
      2 * W * ∑ j ∈ laterPositionRange K H,
        ((R * (4 * W)) / n j + 1) := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let O := nearHalfOutsideBlockOffCenterConditions
    n K H W A X p L sR B
  let Oold := nearHalfOffCenterConditions n K H W A X p L sR
  have hsub : O ⊆ Oold := by
    intro u hu
    have huData := Finset.mem_sdiff.mp hu
    have huOutside := huData.1
    have huNotCenter := huData.2
    have huOutsideData := Finset.mem_filter.mp huOutside
    have huOldCompat : u ∈ compatibleTwoWindowConditions n K H W A X p := by
      have huOutBase := (Finset.mem_filter.mp huOutsideData.1).1
      exact Finset.mem_filter.mpr ⟨huOutBase, huOutsideData.2⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨huOldCompat, ?_⟩
    intro huOldCenter
    apply huNotCenter
    apply Finset.mem_filter.mpr
    exact ⟨huOldCenter, (Finset.mem_filter.mp huOutsideData.1).2⟩
  calc
    (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) ≤
      ∑ u ∈ Oold, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ 2 * W * ∑ j ∈ laterPositionRange K H,
        ((R * (4 * W)) / n j + 1) := by
      exact nearHalf_offCenter_budget_le n hpos K H L J X r v R
        hL hX hrUpper hsRWindow

end Research

/-!
# Odd reduced sharp quotients isolate a finite dyadic chain
-/

namespace Research

/-- For an even-quotient near-half shift, an odd reduced sharp-period
quotient forces the target residue to stay at least one quarter of the sharp
gcd away from the half-period.  This is the lower-bound counterpart to F-079's
upper displacement estimate. -/
theorem odd_sharpGcd_le_four_nearHalf_distance
    (P n X r v : ℕ) (hn : 0 < n)
    (hPX : P ∣ X)
    (hX : X = r + (2 * n) * v) (hv : Even v)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P)) :
    (fibLambertPeriod n).gcd P ≤ 4 * r.dist n := by
  let d := fibLambertPeriod n
  let g := d.gcd P
  let Q := d / g
  have hdpos : 0 < d := by
    dsimp [d]
    unfold fibLambertPeriod
    split_ifs <;> omega
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left P hdpos
  have hgd : g ∣ d := by
    dsimp [g]
    exact Nat.gcd_dvd_left _ _
  have hgP : g ∣ P := by
    dsimp [g]
    exact Nat.gcd_dvd_right _ _
  have hdFour : d ∣ 4 * n := by
    dsimp [d]
    unfold fibLambertPeriod
    split_ifs
    · exact ⟨2, by ring⟩
    · exact dvd_rfl
  have hgFour : g ∣ 4 * n := hgd.trans hdFour
  have hgX : g ∣ X := hgP.trans hPX
  obtain ⟨z, hz⟩ := hv
  have hgTerm : g ∣ (2 * n) * v := by
    have hrewrite : (2 * n) * v = (4 * n) * z := by
      rw [hz]
      ring
    rw [hrewrite]
    exact dvd_mul_of_dvd_left hgFour z
  have hgr : g ∣ r := by
    apply (Nat.dvd_add_iff_left hgTerm).mpr
    rw [← hX]
    exact hgX
  have hoddQ : Odd Q := by
    simpa [Q, d, g] using hodd
  have hrne : r ≠ n := by
    intro hrn
    have hgn : g ∣ n := by simpa [hrn] using hgr
    let u := n / g
    have hnfac : g * u = n := by
      dsimp [u]
      exact Nat.mul_div_cancel' hgn
    have hdfac : g * Q = d := by
      dsimp [Q]
      exact Nat.mul_div_cancel' hgd
    obtain ⟨a, ha⟩ := hoddQ
    by_cases he : Even n
    · have hd : d = 2 * n := by simp [d, fibLambertPeriod, he]
      have heq : g * Q = g * (2 * u) := by
        calc
          g * Q = d := hdfac
          _ = 2 * n := hd
          _ = g * (2 * u) := by rw [← hnfac]; ring
      have hQeq : Q = 2 * u := Nat.mul_left_cancel hgpos heq
      omega
    · have hd : d = 4 * n := by simp [d, fibLambertPeriod, he]
      have heq : g * Q = g * (4 * u) := by
        calc
          g * Q = d := hdfac
          _ = 4 * n := hd
          _ = g * (4 * u) := by rw [← hnfac]; ring
      have hQeq : Q = 4 * u := Nat.mul_left_cancel hgpos heq
      omega
  have hgDist : g ∣ 4 * r.dist n := by
    have hdvd := dvd_natDist_of_dvd g (4 * r) (4 * n)
      (by simpa [mul_comm] using dvd_mul_of_dvd_left hgr 4) hgFour
    simpa [Nat.dist_mul_left] using hdvd
  have hdistPos : 0 < 4 * r.dist n := by
    exact mul_pos (by omega) (Nat.dist_pos_of_ne hrne)
  exact Nat.le_of_dvd hdistPos hgDist

/-- If a near-half residue is farther than the symmetric window from the exact
half-period, shifting the root window cannot hit even the root divisibility
lattice.  Hence every component of a finite dyadic chain vanishes in the
shifted neighboring windows, and the root itself gives one isolated aggregate
mismatch. -/
theorem dyadicChainCoeff_nearHalf_symmetric_pattern_of_distance
    (n R w X r v : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hw : w < n) (hX : X = r + (2 * n) * v)
    (hrpos : 0 < r) (hrlt : r < 2 * n)
    (hwr : w < r) (hrw : r + w < 2 * n)
    (hwdist : w < r.dist n) :
    let A := n - w
    (∀ s < w, dyadicChainCoeff n R (A + s + X) =
      dyadicChainCoeff n R (A + s)) ∧
    dyadicChainCoeff n R (A + w + X) ≠
      dyadicChainCoeff n R (A + w) ∧
    (∀ s < w, dyadicChainCoeff n R (A + w + 1 + s + X) =
      dyadicChainCoeff n R (A + w + 1 + s)) := by
  let A := n - w
  let rho := r % n
  have hrne : r ≠ n := by
    intro heq
    rw [heq, Nat.dist_self] at hwdist
    omega
  have hrho : X % n = rho := by
    dsimp [rho]
    have hdvd : n ∣ (2 * n) * v := ⟨2 * v, by ring⟩
    rw [hX, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero,
      Nat.mod_mod]
  have hrhopos : 0 < rho := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · dsimp [rho]
      rw [Nat.mod_eq_of_lt hrn]
      exact hrpos
    · have hrsub : r % n = r - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp [rho]
      rw [hrsub]
      omega
  have hrholt : rho < n := Nat.mod_lt _ hn
  have hwrho : w < rho := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · have hrhoeq : rho = r := by
        dsimp [rho]
        exact Nat.mod_eq_of_lt hrn
      rw [hrhoeq]
      exact hwr
    · have hrhoeq : rho = r - n := by
        dsimp [rho]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hdist : r.dist n = r - n := Nat.dist_eq_sub_of_le_right hnr.le
      rw [hrhoeq, ← hdist]
      exact hwdist
  have hrhoW : rho + w < n := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · have hrhoeq : rho = r := by
        dsimp [rho]
        exact Nat.mod_eq_of_lt hrn
      have hdist : r.dist n = n - r := Nat.dist_eq_sub_of_le hrn.le
      rw [hrhoeq]
      rw [hdist] at hwdist
      omega
    · have hrhoeq : rho = r - n := by
        dsimp [rho]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hrhoeq]
      omega
  have hAL : A + w = n := by dsimp [A]; omega
  have hpreBase (s : ℕ) (hs : s < w) : ¬n ∣ A + s := by
    intro hdvd
    have hapos : 0 < A + s := by dsimp [A]; omega
    have hale : n ≤ A + s := Nat.le_of_dvd hapos hdvd
    dsimp [A] at hale
    omega
  have hpreShift (s : ℕ) (hs : s < w) : ¬n ∣ A + s + X := by
    intro hdvd
    have hmod0 : (A + s + X) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have htpos : 0 < rho - w + s := by omega
    have htlt : rho - w + s < n := by omega
    have hmod : (A + s + X) % n = rho - w + s := by
      rw [Nat.add_mod, hrho, Nat.mod_eq_of_lt
        (show A + s < n by dsimp [A]; omega)]
      have heq : A + s + rho = n + (rho - w + s) := by
        dsimp [A]
        omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt htlt]
    omega
  have hpostBase (s : ℕ) (hs : s < w) :
      ¬n ∣ A + w + 1 + s := by
    rw [hAL]
    intro hdvd
    have hdiff : n ∣ (n + (1 + s)) - n :=
      Nat.dvd_sub (by simpa [add_assoc] using hdvd) (dvd_refl n)
    have heq : (n + (1 + s)) - n = 1 + s := by omega
    rw [heq] at hdiff
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + s) hdiff
    omega
  have hpostShift (s : ℕ) (hs : s < w) :
      ¬n ∣ A + w + 1 + s + X := by
    intro hdvd
    have hmod0 := Nat.mod_eq_zero_of_dvd hdvd
    have htpos : 0 < rho + 1 + s := by omega
    have htlt : rho + 1 + s < n := by omega
    have hmod : (A + w + 1 + s + X) % n = rho + 1 + s := by
      rw [hAL, Nat.add_mod, hrho]
      have hbaseMod : (n + 1 + s) % n = 1 + s := by
        rw [show n + 1 + s = n + (1 + s) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hbaseMod, show 1 + s + rho = rho + 1 + s by omega,
        Nat.mod_eq_of_lt htlt]
    omega
  have hcenterShift : ¬n ∣ n + X := by
    intro hdvd
    have hmod0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmod : (n + X) % n = rho := by
      rw [Nat.add_mod_left, hrho]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpreShift s hs),
      dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpreBase s hs)]
  · rw [hAL, dyadicChainCoeff_at_root n R hn hR,
      dyadicChainCoeff_eq_zero_of_not_dvd n R _ hcenterShift]
    norm_num
  · intro s hs
    rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpostShift s hs),
      dyadicChainCoeff_eq_zero_of_not_dvd n R _ (hpostBase s hs)]

end Research
/-!
# Complete arithmetic package for odd-quotient finite dyadic-chain targets
-/

namespace Research

/-- A genuinely new sharp period with odd reduced quotient cannot have its
support period `2n` already absorbed by the prefix period. -/
theorem not_two_mul_dvd_of_new_and_odd_reduced_sharpPeriod
    (P n : ℕ) (hn : 0 < n)
    (hnew : ¬fibLambertPeriod n ∣ P)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P)) :
    ¬2 * n ∣ P := by
  intro htwoP
  by_cases he : Even n
  · apply hnew
    simpa [fibLambertPeriod, he] using htwoP
  · let d := fibLambertPeriod n
    let g := d.gcd P
    let Q := d / g
    have hd : d = 4 * n := by simp [d, fibLambertPeriod, he]
    have hdpos : 0 < d := by rw [hd]; omega
    have hgpos : 0 < g := by
      dsimp [g]
      exact Nat.gcd_pos_of_pos_left P hdpos
    have hgd : g ∣ d := by
      dsimp [g]
      exact Nat.gcd_dvd_left _ _
    have hgP : g ∣ P := by
      dsimp [g]
      exact Nat.gcd_dvd_right _ _
    have htwoD : 2 * n ∣ d := by rw [hd]; exact ⟨2, by ring⟩
    have htwoG : 2 * n ∣ g := by
      dsimp [g]
      exact Nat.dvd_gcd htwoD htwoP
    have hfac : g * Q = d := by
      dsimp [Q]
      exact Nat.mul_div_cancel' hgd
    have hoddQ : Odd Q := by simpa [Q, d, g] using hodd
    obtain ⟨a, ha⟩ := hoddQ
    have hQone : Q = 1 := by
      by_contra hne
      have hQthree : 3 ≤ Q := by omega
      have hlarge : 3 * (2 * n) ≤ g * Q := by
        calc
          3 * (2 * n) ≤ 3 * g := Nat.mul_le_mul_left 3
            (Nat.le_of_dvd hgpos htwoG)
          _ ≤ g * Q := by nlinarith
      rw [hfac, hd] at hlarge
      omega
    have hgdEq : g = d := by
      rw [hQone, mul_one] at hfac
      exact hfac
    apply hnew
    change d ∣ P
    rw [← hgdEq]
    exact hgP

/-- If `2n` is not absorbed, the gcd with `4n` is at most one third of
`4n`. This gives coarse but uniform middle-half margins for F-079's residue. -/
theorem three_mul_gcd_four_le_of_not_two_mul_dvd
    (P n : ℕ) (hn : 0 < n) (hndvd : ¬2 * n ∣ P) :
    3 * (4 * n).gcd P ≤ 4 * n := by
  let g := (4 * n).gcd P
  let Q := (4 * n) / g
  have hfour : 0 < 4 * n := by omega
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left P hfour
  have hgd : g ∣ 4 * n := by
    dsimp [g]
    exact Nat.gcd_dvd_left _ _
  have hgP : g ∣ P := by
    dsimp [g]
    exact Nat.gcd_dvd_right _ _
  have hfac : g * Q = 4 * n := by
    dsimp [Q]
    exact Nat.mul_div_cancel' hgd
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact Nat.div_pos (Nat.gcd_le_left P hfour) hgpos
  have hQthree : 3 ≤ Q := by
    by_contra hnot
    have hcases : Q = 1 ∨ Q = 2 := by omega
    rcases hcases with hQone | hQtwo
    · have hgEq : g = 4 * n := by
        rw [hQone, mul_one] at hfac
        exact hfac
      apply hndvd
      apply dvd_trans (show 2 * n ∣ 4 * n by exact ⟨2, by ring⟩)
      rw [← hgEq]
      exact hgP
    · have hgEq : g = 2 * n := by
        rw [hQtwo] at hfac
        omega
      apply hndvd
      rw [← hgEq]
      exact hgP
  calc
    3 * g ≤ g * Q := by nlinarith
    _ = 4 * n := hfac

/-- Full target-production package.  A new odd reduced sharp quotient, a
window shorter than one eighth of the sharp gcd, and `3w<n` produce a bounded
prefix-period multiple giving an isolated symmetric pattern for every
nonempty finite dyadic completion chain. -/
theorem exists_oddReducedSharp_dyadicChain_nearHalf_window_package
    (P n R w : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hnew : ¬fibLambertPeriod n ∣ P)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P))
    (hwindow : 8 * w ≤ (fibLambertPeriod n).gcd P)
    (hwsmall : 3 * w < n) :
    ∃ X r v : ℕ,
      P ∣ X ∧ X < (4 * n) * P ∧
      X = r + (2 * n) * v ∧ Even v ∧
      0 < r ∧ r < 2 * n ∧
      w < r ∧ r + w < 2 * n ∧
      (∀ s < w, dyadicChainCoeff n R (n - w + s + X) =
        dyadicChainCoeff n R (n - w + s)) ∧
      dyadicChainCoeff n R (n - w + w + X) ≠
        dyadicChainCoeff n R (n - w + w) ∧
      (∀ s < w, dyadicChainCoeff n R
          (n - w + w + 1 + s + X) =
        dyadicChainCoeff n R (n - w + w + 1 + s)) := by
  have hndvd := not_two_mul_dvd_of_new_and_odd_reduced_sharpPeriod
    P n hn hnew hodd
  obtain ⟨X, r, v, hPX, hXbound, hX, hv, hrpos, hrlt, hnear⟩ :=
    exists_nearHalf_evenQuotient_multiplier P n hn hndvd
  have hlower := odd_sharpGcd_le_four_nearHalf_distance
    P n X r v hn hPX hX hv hodd
  have hwdist : w < r.dist n := by
    have hgpos : 0 < (fibLambertPeriod n).gcd P :=
      Nat.gcd_pos_of_pos_left P (by
        unfold fibLambertPeriod
        split_ifs <;> omega)
    omega
  have hthree := three_mul_gcd_four_le_of_not_two_mul_dvd P n hn hndvd
  have hdistCoarse : 3 * r.dist n ≤ 2 * n := by omega
  have hrne : r ≠ n := by
    intro heq
    rw [heq, Nat.dist_self] at hwdist
    omega
  have hwr : w < r := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · have hdist : r.dist n = n - r := Nat.dist_eq_sub_of_le hrn.le
      rw [hdist] at hdistCoarse
      omega
    · omega
  have hrw : r + w < 2 * n := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · omega
    · have hdist : r.dist n = r - n := Nat.dist_eq_sub_of_le_right hnr.le
      rw [hdist] at hdistCoarse
      omega
  have hpattern := dyadicChainCoeff_nearHalf_symmetric_pattern_of_distance
    n R w X r v hn hR (by omega) hX hrpos hrlt hwr hrw hwdist
  exact ⟨X, r, v, hPX, hXbound, hX, hv, hrpos, hrlt, hwr, hrw,
    hpattern.1, hpattern.2.1, hpattern.2.2⟩

end Research

/-!
# Norm gate for a finite central mismatch block
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- A finite coefficient-difference block whose base-`φ⁻¹` value has a fixed
positive lower bound, followed by a sufficiently long equal block, forces the
two coefficient tails to be different. -/
theorem selected_coefficientTail_ne_of_finiteMismatchBlock
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (N M B J : ℕ) (η : ℝ)
    (hblockLower : η ≤
      |∑ t ∈ Finset.range B,
        ((selectedFibLambertCoeff n (N + t) -
          selectedFibLambertCoeff n (M + t) : ℤ) : ℝ) * (φ⁻¹) ^ t|)
    (hpost : ∀ t < J,
      selectedFibLambertCoeff n (N + B + t) =
        selectedFibLambertCoeff n (M + B + t))
    (hsmallPost :
      (φ⁻¹) ^ (B + J) *
        (indexCountTailBound n (N + B + J) +
          indexCountTailBound n (M + B + J)) < η) :
    coefficientTail (selectedFibLambertCoeff n) N ≠
      coefficientTail (selectedFibLambertCoeff n) M := by
  let C := selectedFibLambertCoeff n
  let r : ℝ := φ⁻¹
  let D : ℝ := ∑ t ∈ Finset.range B,
    ((C (N + t) - C (M + t) : ℤ) : ℝ) * r ^ t
  have hsum := (hasSum_selectedFibLambertCoeff n hpos hmono).summable
  have hsplitN := coefficientTail_eq_block_add C hsum N B
  have hsplitM := coefficientTail_eq_block_add C hsum M B
  have hpostFactor := coefficientTail_sub_eq_pow_mul_of_block_eq
    C hsum (N + B) (M + B) J hpost
  have hformula :
      coefficientTail C N - coefficientTail C M =
        D + r ^ (B + J) *
          (coefficientTail C (N + B + J) -
            coefficientTail C (M + B + J)) := by
    rw [hsplitN, hsplitM]
    calc
      (∑ t ∈ Finset.range B, (C (N + t) : ℝ) * φ⁻¹ ^ t) +
            φ⁻¹ ^ B * coefficientTail C (N + B) -
          ((∑ t ∈ Finset.range B, (C (M + t) : ℝ) * φ⁻¹ ^ t) +
            φ⁻¹ ^ B * coefficientTail C (M + B)) =
          ((∑ t ∈ Finset.range B, (C (N + t) : ℝ) * φ⁻¹ ^ t) -
            ∑ t ∈ Finset.range B, (C (M + t) : ℝ) * φ⁻¹ ^ t) +
            φ⁻¹ ^ B * (coefficientTail C (N + B) -
              coefficientTail C (M + B)) := by ring
      _ = D + φ⁻¹ ^ B * (coefficientTail C (N + B) -
              coefficientTail C (M + B)) := by
        apply congrArg₂ (· + ·)
        · dsimp [D, r]
          push_cast
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t ht
          ring
        · rfl
      _ = D + r ^ (B + J) *
          (coefficientTail C (N + B + J) -
            coefficientTail C (M + B + J)) := by
        rw [hpostFactor, pow_add]
        dsimp [r]
        ring
  have hlater :
      |coefficientTail C (N + B + J) -
        coefficientTail C (M + B + J)| ≤
        indexCountTailBound n (N + B + J) +
          indexCountTailBound n (M + B + J) := by
    exact (abs_sub _ _).trans <| add_le_add
      (abs_selected_coefficientTail_le_indexCount n hpos hmono (N + B + J))
      (abs_selected_coefficientTail_le_indexCount n hpos hmono (M + B + J))
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact inv_nonneg.mpr Real.goldenRatio_pos.le
  have hrem :
      |r ^ (B + J) *
        (coefficientTail C (N + B + J) -
          coefficientTail C (M + B + J))| < η := by
    rw [abs_mul, abs_pow, abs_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left hlater (pow_nonneg hr0 _)).trans_lt
      (by simpa [r] using hsmallPost)
  intro heq
  have hzero : coefficientTail C N - coefficientTail C M = 0 :=
    sub_eq_zero.mpr heq
  rw [hzero] at hformula
  have habsEq : |D| =
      |r ^ (B + J) *
        (coefficientTail C (N + B + J) -
          coefficientTail C (M + B + J))| := by
    rw [← abs_neg]
    congr 1
    linarith
  have hlower : η ≤ |D| := by
    simpa [D, r, C] using hblockLower
  rw [habsEq] at hlower
  exact (not_lt_of_ge hlower) hrem

/-- Arbitrary-pair norm obstruction with a finite central mismatch block in
place of one isolated mismatch. -/
theorem selected_finiteMismatchBlock_pair_obstruction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (q : ℕ) (hq : 0 < q) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair q T Tconj)
    (N M L B J : ℕ) (η : ℝ)
    (hpre : ∀ t < L,
      selectedFibLambertCoeff n (N + t) =
        selectedFibLambertCoeff n (M + t))
    (hblockLower : η ≤
      |∑ t ∈ Finset.range B,
        ((selectedFibLambertCoeff n (N + L + t) -
          selectedFibLambertCoeff n (M + L + t) : ℤ) : ℝ) * (φ⁻¹) ^ t|)
    (hpost : ∀ t < J,
      selectedFibLambertCoeff n (N + L + B + t) =
        selectedFibLambertCoeff n (M + L + B + t))
    (hsmallPost :
      (φ⁻¹) ^ (B + J) *
        (indexCountTailBound n (N + L + B + J) +
          indexCountTailBound n (M + L + B + J)) < η)
    (hsmallPre :
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + L) +
            indexCountTailBound n (M + L)) *
        (indexCountConjugateBound n Tconj N +
          indexCountConjugateBound n Tconj M) <
      (((q : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  apply selected_matched_block_pair_obstruction
    n hpos hmono q hq T Tconj hsum htotal N M L hpre
  · have hne := selected_coefficientTail_ne_of_finiteMismatchBlock
      n hpos hmono (N + L) (M + L) B J η hblockLower
        (by
          intro t ht
          simpa [add_assoc] using hpost t ht)
        (by simpa [add_assoc] using hsmallPost)
    have hsummable := (hasSum_selectedFibLambertCoeff n hpos hmono).summable
    have hfactor := coefficientTail_sub_eq_pow_mul_of_block_eq
      (selectedFibLambertCoeff n) hsummable N M L hpre
    intro heq
    have hz : coefficientTail (selectedFibLambertCoeff n) N -
        coefficientTail (selectedFibLambertCoeff n) M = 0 :=
      sub_eq_zero.mpr heq
    rw [hz] at hfactor
    have hpne : (φ⁻¹ : ℝ) ^ L ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero Real.goldenRatio_ne_zero)
    exact hne (sub_eq_zero.mp
      (mul_eq_zero.mp hfactor.symm |>.resolve_left hpne))
  · exact hsmallPre

end Research

/-!
# The two-spike finite block produced by a near-half dyadic chain
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

lemma not_dvd_of_pos_lt_two_mul_ne
    (n x : ℕ) (hx : 0 < x) (hxlt : x < 2 * n)
    (hxne : x ≠ n) :
    ¬n ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases lt_or_gt_of_ne hxne with hxn | hnx
  · rw [Nat.mod_eq_of_lt hxn]
    omega
  · rw [Nat.mod_eq_sub_mod hnx.le, Nat.mod_eq_of_lt (by omega)]
    omega

/-- At an odd multiple of the selected double level, a nontrivial finite
chain contributes exactly one: the root contribution vanishes, the double
contributes one, and all higher levels have too much two-adic divisibility. -/
theorem dyadicChainCoeff_at_double_add_four_mul
    (n R z : ℕ) (hn : 0 < n) (hR : 2 ≤ R) :
    dyadicChainCoeff n R (2 * n + 4 * n * z) = 1 := by
  unfold dyadicChainCoeff
  rw [Finset.sum_eq_single 1]
  · have heven : Even (2 * n) := ⟨n, by omega⟩
    have hp := fibLambertCoeff_add_period_mul_minimal
      (2 * n) (2 * n) z
    have hself := fibLambertCoeff_self (2 * n) (by omega)
    rw [hself] at hp
    simpa [fibLambertPeriod, heven, pow_one, mul_assoc, mul_comm,
      mul_left_comm] using hp
  · intro j hj hjne
    have hjR : j < R := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst j
      simp only [pow_zero, mul_one]
      apply fibLambertCoeff_eq_zero_of_mod_two_mul_ne n _ hn
      have hdvd : 2 * n ∣ 2 * n + 4 * n * z := by
        refine ⟨1 + 2 * z, ?_⟩
        ring
      rw [Nat.mod_eq_zero_of_dvd hdvd]
      omega
    · have hjtwo : 2 ≤ j := by omega
      apply fibLambertCoeff_eq_zero_of_not_dvd
      intro hdvd
      have hfactor : 2 * n + 4 * n * z = n * (2 * (1 + 2 * z)) := by
        ring
      have hpowDvd : 2 ^ j ∣ 2 * (1 + 2 * z) := by
        apply (Nat.mul_dvd_mul_iff_left hn).mp
        simpa [hfactor] using hdvd
      have hpowEq : 2 ^ j = 2 * 2 ^ (j - 1) := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp [pow_succ, mul_comm]
      have hrest : 2 ^ (j - 1) ∣ 1 + 2 * z := by
        apply (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp
        simpa [hpowEq] using hpowDvd
      have htwoPow : 2 ∣ 2 ^ (j - 1) := by
        simpa using Nat.pow_dvd_pow 2 (show 1 ≤ j - 1 by omega)
      have htwoOdd : 2 ∣ 1 + 2 * z := htwoPow.trans hrest
      obtain ⟨a, ha⟩ := htwoOdd
      omega
  · intro hnot
    exfalso
    apply hnot
    simp
    omega

/-- In a short symmetric root neighborhood, the unshifted finite chain is the
single spike at the root. -/
theorem dyadicChainCoeff_local_root_formula
    (n R W t : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hW : W < n) (ht : t < 2 * W + 1) :
    dyadicChainCoeff n R (n - W + t) = if t = W then 1 else 0 := by
  by_cases htw : t = W
  · subst t
    rw [show n - W + W = n by omega,
      dyadicChainCoeff_at_root n R hn hR]
    simp
  · have hxpos : 0 < n - W + t := by omega
    have hxlt : n - W + t < 2 * n := by omega
    have hxne : n - W + t ≠ n := by omega
    rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _
      (not_dvd_of_pos_lt_two_mul_ne n _ hxpos hxlt hxne)]
    simp [htw]

/-- Under an even-quotient near-half shift, the shifted finite chain is the
single spike at the unique offset where `r-W+t=n`. -/
theorem dyadicChainCoeff_local_shift_formula
    (n R W X r v e t : ℕ) (hn : 0 < n) (hR : 2 ≤ R)
    (hW : W < n) (hX : X = r + (2 * n) * v) (hv : Even v)
    (hWr : W < r) (hrW : r + W < 2 * n)
    (he : r - W + e = n)
    (ht : t < 2 * W + 1) :
    dyadicChainCoeff n R (n - W + t + X) =
      if t = e then 1 else 0 := by
  obtain ⟨z, hz⟩ := hv
  have hterm : (2 * n) * v = 4 * n * z := by rw [hz]; ring
  have hdecomp (u : ℕ) :
      n - W + u + X = (n + 4 * n * z) + (r - W + u) := by
    rw [hX, hterm]
    omega
  by_cases hte : t = e
  · subst t
    have hvalue : n - W + e + X = 2 * n + 4 * n * z := by
      rw [hdecomp, he]
      ring
    rw [hvalue, dyadicChainCoeff_at_double_add_four_mul n R z hn hR]
    simp
  · have hztpos : 0 < r - W + t := by omega
    have hztlt : r - W + t < 2 * n := by omega
    have hztne : r - W + t ≠ n := by
      intro heq
      have : t = e := by omega
      exact hte this
    have hnot : ¬n ∣ n - W + t + X := by
      rw [hdecomp]
      have hknown : n ∣ n + 4 * n * z := by
        refine ⟨1 + 4 * z, ?_⟩
        ring
      intro hdvd
      exact (not_dvd_of_pos_lt_two_mul_ne n _ hztpos hztlt hztne)
        ((Nat.dvd_add_iff_right hknown).mpr hdvd)
    rw [dyadicChainCoeff_eq_zero_of_not_dvd n R _ hnot]
    simp [hte]

private theorem twoSpike_neg_pos_sum_eq
    (D : ℕ) (hD : 0 < D) :
    (∑ t ∈ Finset.range (D + 1),
      (if t = 0 then (-1 : ℝ) else if t = D then 1 else 0) *
        (φ⁻¹) ^ t) = -(1 - (φ⁻¹) ^ D) := by
  let f₀ : ℕ → ℝ := fun t => if t = 0 then -(φ⁻¹) ^ t else 0
  let fD : ℕ → ℝ := fun t => if t = D then (φ⁻¹) ^ t else 0
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  have h0D : (0 : ℕ) ≠ D := Ne.symm hD0
  have hsplit :
      (∑ t ∈ Finset.range (D + 1),
        (if t = 0 then (-1 : ℝ) else if t = D then 1 else 0) *
          (φ⁻¹) ^ t) =
      (∑ t ∈ Finset.range (D + 1), f₀ t) +
        ∑ t ∈ Finset.range (D + 1), fD t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      simp [f₀, fD, h0D]
    · by_cases htD : t = D
      · subst t
        simp [f₀, fD, hD0]
      · simp [f₀, fD, ht0, htD]
  have hs0 : (∑ t ∈ Finset.range (D + 1), f₀ t) = -(φ⁻¹) ^ 0 := by
    calc
      (∑ t ∈ Finset.range (D + 1), f₀ t) = f₀ 0 := by
        apply Finset.sum_eq_single 0
        · intro b hb hb0
          simp [f₀, hb0]
        · simp [f₀]
      _ = -(φ⁻¹) ^ 0 := by simp [f₀]
  have hsD : (∑ t ∈ Finset.range (D + 1), fD t) = (φ⁻¹) ^ D := by
    calc
      (∑ t ∈ Finset.range (D + 1), fD t) = fD D := by
        apply Finset.sum_eq_single D
        · intro b hb hbD
          simp [fD, hbD]
        · intro hnot
          exfalso
          apply hnot
          simp
      _ = (φ⁻¹) ^ D := by simp [fD]
  rw [hsplit, hs0, hsD]
  simp
  ring

private theorem twoSpike_pos_neg_sum_eq
    (D : ℕ) (hD : 0 < D) :
    (∑ t ∈ Finset.range (D + 1),
      (if t = 0 then (1 : ℝ) else if t = D then -1 else 0) *
        (φ⁻¹) ^ t) = 1 - (φ⁻¹) ^ D := by
  have hneg := twoSpike_neg_pos_sum_eq D hD
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  calc
    (∑ t ∈ Finset.range (D + 1),
      (if t = 0 then (1 : ℝ) else if t = D then -1 else 0) *
        (φ⁻¹) ^ t) =
      -∑ t ∈ Finset.range (D + 1),
        (if t = 0 then (-1 : ℝ) else if t = D then 1 else 0) *
          (φ⁻¹) ^ t := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t ht
            by_cases ht0 : t = 0
            · subst t
              simp
            · by_cases htD : t = D
              · subst t
                simp [hD0]
              · simp [ht0, htD]
    _ = 1 - (φ⁻¹) ^ D := by rw [hneg]; ring

/-- Both orientations of a unit two-spike block have weighted absolute value at
least `1-φ⁻¹`, uniformly in their positive separation. -/
theorem one_sub_invPhi_le_abs_twoSpike_sum
    (D : ℕ) (hD : 0 < D) (positiveFirst : Bool) :
    1 - φ⁻¹ ≤
      |∑ t ∈ Finset.range (D + 1),
        (if positiveFirst then
          (if t = 0 then (1 : ℝ) else if t = D then -1 else 0)
        else
          (if t = 0 then (-1 : ℝ) else if t = D then 1 else 0)) *
          (φ⁻¹) ^ t| := by
  have hr0 : 0 ≤ (φ⁻¹ : ℝ) := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hrle : (φ⁻¹ : ℝ) ≤ 1 :=
    (inv_le_one₀ Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio.le
  have hpow : (φ⁻¹ : ℝ) ^ D ≤ φ⁻¹ := by
    simpa using pow_le_pow_of_le_one hr0 hrle (show 1 ≤ D by omega)
  have hpowOne : (φ⁻¹ : ℝ) ^ D ≤ 1 := hpow.trans hrle
  cases positiveFirst
  · change 1 - φ⁻¹ ≤
      |∑ t ∈ Finset.range (D + 1),
        (if t = 0 then (-1 : ℝ) else if t = D then 1 else 0) *
          (φ⁻¹) ^ t|
    rw [twoSpike_neg_pos_sum_eq D hD, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hpowOne)]
    linarith
  · change 1 - φ⁻¹ ≤
      |∑ t ∈ Finset.range (D + 1),
        (if t = 0 then (1 : ℝ) else if t = D then -1 else 0) *
          (φ⁻¹) ^ t|
    rw [twoSpike_pos_neg_sum_eq D hD,
      abs_of_nonneg (sub_nonneg.mpr hpowOne)]
    linarith

end Research

/-!
# Packaging the close near-half two-spike cluster
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- When the near-half displacement `δ` is shorter than an ambient symmetric
window `W`, a nontrivial finite dyadic chain has a two-spike mismatch block of
length `δ+1`, with equal coefficient blocks on both sides and exact weighted
size at least `1-φ⁻¹`. -/
theorem exists_dyadicChain_finiteMismatchBlock_of_close_nearHalf
    (n R W X r v : ℕ) (hn : 0 < n) (hR : 2 ≤ R)
    (hWn : W < n) (hX : X = r + (2 * n) * v) (hv : Even v)
    (hWr : W < r) (hrW : r + W < 2 * n)
    (hrne : r ≠ n) (hclose : r.dist n < W) :
    ∃ L B J : ℕ,
      L + B + J = 2 * W + 1 ∧
      B = r.dist n + 1 ∧
      W - r.dist n ≤ L ∧ W - r.dist n ≤ J ∧
      (∀ t < L,
        dyadicChainCoeff n R (n - W + t + X) =
          dyadicChainCoeff n R (n - W + t)) ∧
      1 - φ⁻¹ ≤
        |∑ t ∈ Finset.range B,
          ((dyadicChainCoeff n R (n - W + L + t + X) -
            dyadicChainCoeff n R (n - W + L + t) : ℤ) : ℝ) *
              (φ⁻¹) ^ t| ∧
      (∀ t < J,
        dyadicChainCoeff n R (n - W + L + B + t + X) =
          dyadicChainCoeff n R (n - W + L + B + t)) := by
  let δ := r.dist n
  have hδpos : 0 < δ := Nat.dist_pos_of_ne hrne
  have hroot (t : ℕ) (ht : t < 2 * W + 1) :
      dyadicChainCoeff n R (n - W + t) = if t = W then 1 else 0 :=
    dyadicChainCoeff_local_root_formula n R W t hn (by omega) hWn ht
  rcases lt_or_gt_of_ne hrne with hrn | hnr
  · have hδ : δ = n - r := Nat.dist_eq_sub_of_le hrn.le
    let e := W + δ
    have he : r - W + e = n := by dsimp [e]; rw [hδ]; omega
    have heRange : e < 2 * W + 1 := by dsimp [e]; omega
    have hshift (t : ℕ) (ht : t < 2 * W + 1) :
        dyadicChainCoeff n R (n - W + t + X) =
          if t = e then 1 else 0 :=
      dyadicChainCoeff_local_shift_formula n R W X r v e t hn hR
        hWn hX hv hWr hrW he ht
    refine ⟨W, δ + 1, W - δ, ?_, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · omega
    · intro t ht
      rw [hshift t (by omega), hroot t (by omega)]
      have hte : t ≠ e := by dsimp [e]; omega
      have htw : t ≠ W := by omega
      simp [hte, htw]
    · calc
        1 - φ⁻¹ ≤
          |∑ t ∈ Finset.range (δ + 1),
            (if t = 0 then (-1 : ℝ) else if t = δ then 1 else 0) *
              (φ⁻¹) ^ t| :=
                one_sub_invPhi_le_abs_twoSpike_sum δ hδpos false
        _ = |∑ t ∈ Finset.range (δ + 1),
          ((dyadicChainCoeff n R (n - W + W + t + X) -
            dyadicChainCoeff n R (n - W + W + t) : ℤ) : ℝ) *
              (φ⁻¹) ^ t| := by
          congr 1
          apply Finset.sum_congr rfl
          intro t ht
          have htδ : t < δ + 1 := Finset.mem_range.mp ht
          have hglobal : W + t < 2 * W + 1 := by omega
          rw [show n - W + W + t + X = n - W + (W + t) + X by omega,
            show n - W + W + t = n - W + (W + t) by omega,
            hshift (W + t) hglobal, hroot (W + t) hglobal]
          by_cases ht0 : t = 0
          · subst t
            simp [e, hδpos.ne']
          · by_cases htδeq : t = δ
            · subst t
              simp [e, hδpos.ne']
            · have hneE : W + t ≠ e := by dsimp [e]; omega
              simp [ht0, htδeq, hneE]
    · intro t ht
      let g := W + (δ + 1) + t
      have hg : g < 2 * W + 1 := by dsimp [g]; omega
      rw [show n - W + W + (δ + 1) + t + X =
          n - W + g + X by dsimp [g]; omega,
        show n - W + W + (δ + 1) + t = n - W + g by
          dsimp [g]; omega,
        hshift g hg, hroot g hg]
      have hge : g ≠ e := by dsimp [g, e]; omega
      have hgw : g ≠ W := by dsimp [g]; omega
      simp [hge, hgw]
  · have hδ : δ = r - n := Nat.dist_eq_sub_of_le_right hnr.le
    let e := W - δ
    have he : r - W + e = n := by dsimp [e]; rw [hδ]; omega
    have heRange : e < 2 * W + 1 := by dsimp [e]; omega
    have hshift (t : ℕ) (ht : t < 2 * W + 1) :
        dyadicChainCoeff n R (n - W + t + X) =
          if t = e then 1 else 0 :=
      dyadicChainCoeff_local_shift_formula n R W X r v e t hn hR
        hWn hX hv hWr hrW he ht
    refine ⟨W - δ, δ + 1, W, ?_, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · omega
    · intro t ht
      rw [hshift t (by omega), hroot t (by omega)]
      have hte : t ≠ e := by dsimp [e]; omega
      have htw : t ≠ W := by omega
      simp [hte, htw]
    · calc
        1 - φ⁻¹ ≤
          |∑ t ∈ Finset.range (δ + 1),
            (if t = 0 then (1 : ℝ) else if t = δ then -1 else 0) *
              (φ⁻¹) ^ t| :=
                one_sub_invPhi_le_abs_twoSpike_sum δ hδpos true
        _ = |∑ t ∈ Finset.range (δ + 1),
          ((dyadicChainCoeff n R (n - W + (W - δ) + t + X) -
            dyadicChainCoeff n R (n - W + (W - δ) + t) : ℤ) : ℝ) *
              (φ⁻¹) ^ t| := by
          congr 1
          apply Finset.sum_congr rfl
          intro t ht
          have htδ : t < δ + 1 := Finset.mem_range.mp ht
          have hglobal : W - δ + t < 2 * W + 1 := by omega
          rw [show n - W + (W - δ) + t + X =
              n - W + (W - δ + t) + X by omega,
            show n - W + (W - δ) + t =
              n - W + (W - δ + t) by omega,
            hshift (W - δ + t) hglobal,
            hroot (W - δ + t) hglobal]
          by_cases ht0 : t = 0
          · subst t
            have hsubne : W - δ ≠ W := by omega
            simp [e, hsubne]
          · by_cases htδeq : t = δ
            · subst t
              have hsum : W - δ + δ = W := by omega
              have hWne : W ≠ W - δ := by omega
              rw [hsum]
              simp [e, hWne, ht0]
            · have hneE : W - δ + t ≠ e := by dsimp [e]; omega
              have hneW : W - δ + t ≠ W := by omega
              simp [ht0, htδeq, hneE, hneW]
    · intro t ht
      let g := W - δ + (δ + 1) + t
      have hg : g < 2 * W + 1 := by dsimp [g]; omega
      rw [show n - W + (W - δ) + (δ + 1) + t + X =
          n - W + g + X by dsimp [g]; omega,
        show n - W + (W - δ) + (δ + 1) + t = n - W + g by
          dsimp [g]; omega,
        hshift g hg, hroot g hg]
      have hge : g ≠ e := by dsimp [g, e]; omega
      have hgw : g ≠ W := by dsimp [g]; omega
      simp [hge, hgw]

end Research

/-!
# Transporting a complete finite-block difference word through the protected sieve
-/

namespace Research

/-- If every component outside a finite block agrees, the full coefficient
difference is exactly the aggregate block difference. -/
theorem selectedFibLambertCoeff_sub_eq_finsetBlock_sub
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (B : Finset ℕ) (H a b : ℕ)
    (hBH : ∀ k ∈ B, k < H)
    (hout : ∀ k, k ∉ B →
      fibLambertCoeff (n k) a = fibLambertCoeff (n k) b) :
    selectedFibLambertCoeff n a - selectedFibLambertCoeff n b =
      selectedPositionFinsetCoeff n B a -
        selectedPositionFinsetCoeff n B b := by
  let Q := max (max a b) H
  have haQ : a ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbQ : b ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hHQ : H ≤ Q := le_max_right _ _
  have hBsub : B ⊆ Finset.range Q := by
    intro k hk
    exact Finset.mem_range.mpr ((hBH k hk).trans_le hHQ)
  rw [← prefixFibLambertCoeff_eq_selected n hpos hmono haQ,
    ← prefixFibLambertCoeff_eq_selected n hpos hmono hbQ]
  unfold prefixFibLambertCoeff
  have houtsum :
      (∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) a) =
        ∑ k ∈ Finset.range Q \ B, fibLambertCoeff (n k) b := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hout k (Finset.mem_sdiff.mp hk).2
  have hsplitA := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) a) hBsub
  have hsplitB := Finset.sum_sdiff
    (f := fun k => fibLambertCoeff (n k) b) hBsub
  unfold selectedPositionFinsetCoeff
  omega

/-- The protected outside-block sieve transports not merely one mismatch, but
the complete coefficient-difference word of the distinguished finite block
through an arbitrary finite comparison window. -/
theorem exists_full_difference_word_of_finsetBlock_protectedSieve
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H W A X p R : ℕ) (B : Finset ℕ)
    (hA : 0 < A) (hKH : K < H)
    (hKB : K ∈ B) (hBupper : ∀ k ∈ B, k < H)
    (hprefix : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (hblockPeriod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p)
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O =
      compatibleOutsideTwoWindowConditions n K H W A X p B)
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p R).card)
    (hcut : A + p * R + X + W < n H) :
    ∃ t < R,
      let N := A + p * t
      ∀ u < W,
        selectedFibLambertCoeff n (N + u + X) -
            selectedFibLambertCoeff n (N + u) =
          selectedPositionFinsetCoeff n B (A + u + X) -
            selectedPositionFinsetCoeff n B (A + u) := by
  obtain ⟨t, htR, hav⟩ :=
    exists_two_windows_avoiding_outside_block_protected
      n hpos hmono K H W A X p R B hA hKH C O hpartition hbudget hcut
  let N := A + p * t
  have htransport (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u) =
        selectedPositionFinsetCoeff n B (A + u) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have htransportX (u : ℕ) :
      selectedPositionFinsetCoeff n B (N + u + X) =
        selectedPositionFinsetCoeff n B (A + u + X) := by
    have hp := selectedPositionFinsetCoeff_add_period_mul
      n B p (A + u + X) t hblockPeriod
    simpa [N, add_assoc, add_comm, add_left_comm] using hp
  have hout (u : ℕ) (hu : u < W) (k : ℕ) (hkB : k ∉ B) :
      fibLambertCoeff (n k) (N + u + X) =
        fibLambertCoeff (n k) (N + u) := by
    by_cases hkK : k < K
    · exact prefix_component_eq_of_minimal_period n K X hprefix k hkK
    · have hKle : K ≤ k := by omega
      have hkNe : k ≠ K := fun heq => hkB (heq ▸ hKB)
      have hKk : K < k := lt_of_le_of_ne hKle (Ne.symm hkNe)
      have hz := hav k hKk hkB u hu
      rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.2,
        fibLambertCoeff_eq_zero_of_not_dvd _ _ hz.1]
  refine ⟨t, htR, ?_⟩
  dsimp only
  intro u hu
  rw [selectedFibLambertCoeff_sub_eq_finsetBlock_sub
    n hpos hmono B H _ _ hBupper (hout u hu),
    htransportX, htransport]

end Research

/-!
# Protected finite mismatch-block gate for an arbitrary quadratic total pair
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- A protected outside-block sieve, a finite aggregate mismatch block with a
fixed weighted lower bound, and the two quadratic norm caps contradict any
fixed scaled golden principal/conjugate pair. -/
theorem finsetBlock_protected_finiteMismatchBlock_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (K H L Bword J A X p R : ℕ) (B : Finset ℕ) (η : ℝ)
    (hA : 0 < A) (hKH : K < H)
    (hKB : K ∈ B) (hBupper : ∀ k ∈ B, k < H)
    (hprefix : ∀ k < K, fibLambertPeriod (n k) ∣ X)
    (hblockPeriod : ∀ k ∈ B, fibLambertPeriod (n k) ∣ p)
    (htargetPre : ∀ s < L,
      selectedPositionFinsetCoeff n B (A + s + X) =
        selectedPositionFinsetCoeff n B (A + s))
    (htargetBlockLower : η ≤
      |∑ s ∈ Finset.range Bword,
        ((selectedPositionFinsetCoeff n B (A + L + s + X) -
          selectedPositionFinsetCoeff n B (A + L + s) : ℤ) : ℝ) *
            (φ⁻¹) ^ s|)
    (htargetPost : ∀ s < J,
      selectedPositionFinsetCoeff n B (A + L + Bword + s + X) =
        selectedPositionFinsetCoeff n B (A + L + Bword + s))
    (C O : Finset ((ℕ × ℕ) × Bool))
    (hpartition : C ∪ O = compatibleOutsideTwoWindowConditions n K H
      (L + Bword + J) A X p B)
    (hbudget :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p R).card)
    (hcut : A + p * R + X + (L + Bword + J) < n H)
    (hsmallPost : ∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ (Bword + J) *
        (indexCountTailBound n (N + X + L + Bword + J) +
          indexCountTailBound n (N + L + Bword + J)) < η)
    (hsmallPre : ∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + X + L) +
            indexCountTailBound n (N + L)) *
        (indexCountConjugateBound n Tconj (N + X) +
          indexCountConjugateBound n Tconj N) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  obtain ⟨t, htR, hword⟩ :=
    exists_full_difference_word_of_finsetBlock_protectedSieve
      n hpos hmono K H (L + Bword + J) A X p R B hA hKH hKB
        hBupper hprefix hblockPeriod C O hpartition hbudget hcut
  let N := A + p * t
  apply selected_finiteMismatchBlock_pair_obstruction
    n hpos hmono qden hqden T Tconj hsum htotal
      (N + X) N L Bword J η
  · intro s hs
    have hd := hword s (by omega)
    apply sub_eq_zero.mp
    calc
      selectedFibLambertCoeff n (N + X + s) -
          selectedFibLambertCoeff n (N + s) =
        selectedPositionFinsetCoeff n B (A + s + X) -
          selectedPositionFinsetCoeff n B (A + s) := by
            simpa [N, add_assoc, add_comm, add_left_comm] using hd
      _ = 0 := sub_eq_zero.mpr (htargetPre s hs)
  · calc
      η ≤ |∑ s ∈ Finset.range Bword,
        ((selectedPositionFinsetCoeff n B (A + L + s + X) -
          selectedPositionFinsetCoeff n B (A + L + s) : ℤ) : ℝ) *
            (φ⁻¹) ^ s| := htargetBlockLower
      _ = |∑ s ∈ Finset.range Bword,
        ((selectedFibLambertCoeff n (N + X + L + s) -
          selectedFibLambertCoeff n (N + L + s) : ℤ) : ℝ) *
            (φ⁻¹) ^ s| := by
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        have hsB : s < Bword := Finset.mem_range.mp hs
        have hd := hword (L + s) (by omega)
        congr 1
        exact_mod_cast (by
          simpa [N, add_assoc, add_comm, add_left_comm] using hd.symm)
  · intro s hs
    have hd := hword (L + Bword + s) (by omega)
    apply sub_eq_zero.mp
    calc
      selectedFibLambertCoeff n (N + X + L + Bword + s) -
          selectedFibLambertCoeff n (N + L + Bword + s) =
        selectedPositionFinsetCoeff n B (A + L + Bword + s + X) -
          selectedPositionFinsetCoeff n B (A + L + Bword + s) := by
            simpa [N, add_assoc, add_comm, add_left_comm] using hd
      _ = 0 := sub_eq_zero.mpr (htargetPost s hs)
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPost t htR
  · simpa [N, add_assoc, add_comm, add_left_comm] using hsmallPre t htR

/-- Uniform cutoff reduction for the finite mismatch-block norm hypotheses. -/
theorem uniform_finsetBlock_finiteMismatch_pair_norm_bounds_of_cutoff
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (qden : ℕ) (Tconj η : ℝ)
    (H L Bword J A X p R : ℕ) (hp : 0 < p)
    (hcut : A + p * R + X + (L + Bword + J) < n H)
    (hpostCap :
      (φ⁻¹) ^ (Bword + J) * (2 * cutoffTailCap H) < η)
    (hpreCap :
      (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    (∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ (Bword + J) *
        (indexCountTailBound n (N + X + L + Bword + J) +
          indexCountTailBound n (N + L + Bword + J)) < η) ∧
    (∀ t < R,
      let N := A + p * t
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + X + L) +
            indexCountTailBound n (N + L)) *
        (indexCountConjugateBound n Tconj (N + X) +
          indexCountConjugateBound n Tconj N) <
      (((qden : ℕ) : ℝ)⁻¹) ^ 2) := by
  have htailCapNonneg := cutoffTailCap_nonneg H
  have hconjCapNonneg := cutoffConjugateCap_nonneg Tconj H
  constructor
  · intro t ht
    let N := A + p * t
    have hpt : p * t < p * R := (Nat.mul_lt_mul_left hp).mpr ht
    have hx₁ : N + X + L + Bword + J < n H := by dsimp [N]; omega
    have hx₂ : N + L + Bword + J < n H := by dsimp [N]; omega
    have hb₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₁
    have hb₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hx₂
    calc
      (φ⁻¹) ^ (Bword + J) *
          (indexCountTailBound n (N + X + L + Bword + J) +
            indexCountTailBound n (N + L + Bword + J)) ≤
        (φ⁻¹) ^ (Bword + J) * (2 * cutoffTailCap H) := by
          gcongr
          linarith
      _ < η := hpostCap
  · intro t ht
    let N := A + p * t
    have hpt : p * t < p * R := (Nat.mul_lt_mul_left hp).mpr ht
    have hxN : N < n H := by dsimp [N]; omega
    have hxNX : N + X < n H := by dsimp [N]; omega
    have hxL : N + L < n H := by dsimp [N]; omega
    have hxXL : N + X + L < n H := by dsimp [N]; omega
    have ht₁ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxXL
    have ht₂ := indexCountTailBound_le_cutoffTailCap n hpos hmono hxL
    have hc₁ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxNX
    have hc₂ := indexCountConjugateBound_le_cutoffConjugateCap
      n hpos hmono Tconj hxN
    have htailSum :
        indexCountTailBound n (N + X + L) +
          indexCountTailBound n (N + L) ≤ 2 * cutoffTailCap H := by
      linarith
    have hconjSum :
        indexCountConjugateBound n Tconj (N + X) +
          indexCountConjugateBound n Tconj N ≤
        2 * cutoffConjugateCap Tconj H := by
      linarith
    have hconjSumNonneg : 0 ≤
        indexCountConjugateBound n Tconj (N + X) +
          indexCountConjugateBound n Tconj N := by
      unfold indexCountConjugateBound
      have hden : 0 < 1 - φ⁻¹ := sub_pos.mpr
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
      positivity
    have hfirstNonneg : 0 ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) := by positivity
    calc
      (φ⁻¹) ^ L *
          (indexCountTailBound n (N + X + L) +
            indexCountTailBound n (N + L)) *
        (indexCountConjugateBound n Tconj (N + X) +
          indexCountConjugateBound n Tconj N) ≤
        (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (indexCountConjugateBound n Tconj (N + X) +
            indexCountConjugateBound n Tconj N) := by
          gcongr
      _ ≤ (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
          (2 * cutoffConjugateCap Tconj H) :=
        mul_le_mul_of_nonneg_left hconjSum hfirstNonneg
      _ < (((qden : ℕ) : ℝ)⁻¹) ^ 2 := hpreCap

end Research

/-!
# Adaptive cardinality, period, and off-budget bounds after deleting a block
-/

namespace Research

open scoped BigOperators

/-- Filtering a finite target block cannot increase the two-per-position bound
for canonical protected primes. -/
theorem nearHalfOutsideBlock_centerPrimeFactors_card_le
    (n : ℕ → ℕ) (K G W A X p L sR : ℕ) (B : Finset ℕ) :
    (centerPrimeFactors
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR B)).card ≤
      2 * (laterPositionRange K G).card := by
  calc
    (centerPrimeFactors
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR B)).card ≤
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR B).card := Finset.card_image_le
    _ ≤ (nearHalfOutsideBlockCenterConditions
        n K G W A X p L sR B).card := Finset.card_image_le
    _ ≤ (nearHalfCenterConditions n K G W A X p L sR).card :=
      Finset.card_filter_le _ _
    _ ≤ 2 * (laterPositionRange K G).card :=
      nearHalfCenterConditions_card_le n K G W A X p L sR

/-- Every canonical prime left after filtering is bounded by any common upper
bound for selected values between `K` and `G`. -/
theorem nearHalfOutsideBlock_centerPrime_le_threshold
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G W A X p L sR Bval z : ℕ) (Block : Finset ℕ)
    (hbound : ∀ j, K < j → j < G → n j ≤ Bval)
    (hz : z ∈ centerPrimeFactors
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR Block)) :
    z ≤ Bval := by
  obtain ⟨q, hqQ, hqz⟩ :=
    (mem_centerPrimeFactors_iff
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR Block) z).mp hz
  obtain ⟨u, huC, hqu⟩ := Finset.mem_image.mp hqQ
  rw [← hqz, ← hqu]
  have huOld := (Finset.mem_filter.mp huC).1
  have huCompat := (Finset.mem_filter.mp huOld).1
  have huBase := (Finset.mem_filter.mp huCompat).1
  have huOuter := Finset.mem_product.mp huBase
  have huInner := Finset.mem_product.mp huOuter.1
  have huPos := Finset.mem_filter.mp huInner.1
  have hjG := Finset.mem_range.mp huPos.1
  have hqpos : 0 < n u.1.1 / (n u.1.1).gcd p := by
    apply Nat.div_pos
    · exact Nat.gcd_le_left p (hpos u.1.1)
    · exact Nat.gcd_pos_of_pos_left p (hpos u.1.1)
  exact (Nat.minFac_le hqpos).trans <|
    (Nat.div_le_self _ _).trans (hbound u.1.1 huPos.2 hjG)

/-- The filtered canonical CRT period obeys the same adaptive threshold-power
bound as the unfiltered one. -/
theorem nearHalfOutsideBlock_centerPrime_product_le_threshold_pow
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G W A X p L sR Bval : ℕ) (Block : Finset ℕ)
    (hBval : 0 < Bval)
    (hbound : ∀ j, K < j → j < G → n j ≤ Bval) :
    let S := centerPrimeFactors
      (nearHalfOutsideBlockCenterReducedModuli
        n K G W A X p L sR Block)
    let d := (laterPositionRange K G).card
    (∏ z ∈ S, z) ≤ Bval ^ (2 * d) := by
  let S := centerPrimeFactors
    (nearHalfOutsideBlockCenterReducedModuli
      n K G W A X p L sR Block)
  let d := (laterPositionRange K G).card
  have hprod : (∏ z ∈ S, z) ≤ Bval ^ S.card := by
    apply Finset.prod_le_pow_card
    intro z hz
    exact nearHalfOutsideBlock_centerPrime_le_threshold
      n hpos K G W A X p L sR Bval z Block hbound hz
  have hcard : S.card ≤ 2 * d :=
    nearHalfOutsideBlock_centerPrimeFactors_card_le
      n K G W A X p L sR Block
  exact hprod.trans (pow_le_pow_right₀ (by omega) hcard)

/-- The outside-block partial-center off-budget is a sub-budget of the old
one, hence inherits its two-tail reciprocal-index estimate. -/
theorem finsetBlock_partialCenter_offBudget_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G H L J X r v R : ℕ) (Block : Finset ℕ)
    (hKG : K < G) (hGH : G ≤ H) (hL : L < n K)
    (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let C0 := nearHalfOutsideBlockCenterConditions
      n K G W A X p L sR Block
    let O := compatibleOutsideTwoWindowConditions
      n K H W A X p Block \ C0
    (∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1)) ≤
      2 * W * ∑ j ∈ laterPositionRange K H,
        ((R * (4 * W)) / n j + 1) +
      2 * W * ∑ j ∈ Finset.Ico G H,
        ((R * (4 * n K)) / n j + 1) := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let C0 := nearHalfOutsideBlockCenterConditions
    n K G W A X p L sR Block
  let O := compatibleOutsideTwoWindowConditions
    n K H W A X p Block \ C0
  let Cold := nearHalfCenterConditions n K G W A X p L sR
  let Oold := compatibleTwoWindowConditions n K H W A X p \ Cold
  have hsub : O ⊆ Oold := by
    intro u hu
    have huData := Finset.mem_sdiff.mp hu
    have huOutside := Finset.mem_filter.mp huData.1
    have huBaseOutside := Finset.mem_filter.mp huOutside.1
    have huOldCompat : u ∈ compatibleTwoWindowConditions n K H W A X p :=
      Finset.mem_filter.mpr ⟨huBaseOutside.1, huOutside.2⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨huOldCompat, ?_⟩
    intro huCold
    apply huData.2
    apply Finset.mem_filter.mpr
    refine ⟨huCold, ?_⟩
    exact huBaseOutside.2
  calc
    (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) ≤
      ∑ u ∈ Oold, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ 2 * W * ∑ j ∈ laterPositionRange K H,
        ((R * (4 * W)) / n j + 1) +
      2 * W * ∑ j ∈ Finset.Ico G H,
        ((R * (4 * n K)) / n j + 1) := by
      exact partialCenter_offBudget_le n hpos K G H L J X r v R
        hKG hGH hL hX hrUpper hsRWindow

/-- The same factor-eight analytic density condition follows from the usual
adaptive bounds after filtering a finite block. -/
theorem finsetBlock_partialCenter_density_eight_of_adaptive_bounds
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (K G H W A X p L sR : ℕ) (Block : Finset ℕ)
    (hbound :
      let d := (laterPositionRange K G).card
      (8 : ℝ) * ((2 * d + 1) * (2 * d + 2) : ℕ) *
        (W ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          W * n K *
            ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1) :
    let Q := nearHalfOutsideBlockCenterReducedModuli
      n K G W A X p L sR Block
    let S := centerPrimeFactors Q
    let D := (S.card + 1) * (S.card + 2)
    (8 : ℝ) * D *
      (W ^ 2 * (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        W * n K * (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹))) < 1 := by
  let Q := nearHalfOutsideBlockCenterReducedModuli
    n K G W A X p L sR Block
  let S := centerPrimeFactors Q
  let d := (laterPositionRange K G).card
  let D := (S.card + 1) * (S.card + 2)
  let Dmax := (2 * d + 1) * (2 * d + 2)
  have hScard : S.card ≤ 2 * d :=
    nearHalfOutsideBlock_centerPrimeFactors_card_le
      n K G W A X p L sR Block
  have hD : D ≤ Dmax := by
    dsimp [D, Dmax]
    exact Nat.mul_le_mul (Nat.add_le_add_right hScard 1)
      (Nat.add_le_add_right hScard 2)
  have htail₁ := sum_laterPositionRange_inv_le
    n hpos c hc hratio K H
  have htail₂ := sum_Ico_inv_le_from n hpos c hc hratio G H
  have hinner :
      W ^ 2 * (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        W * n K * (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) ≤
      W ^ 2 * (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
        W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹) := by
    gcongr
  have hDreal : (D : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hD
  calc
    (8 : ℝ) * D *
      (W ^ 2 * (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        W * n K * (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹))) ≤
      8 * (Dmax : ℝ) *
      (W ^ 2 * (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
        W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) := by
      gcongr
    _ < 1 := by simpa [d, Dmax] using hbound

end Research

/-!
# A bounded range for the outside-block partial-center protected sieve
-/

namespace Research

open scoped BigOperators


/-- A strengthened, quantitative version of F-086.  With the slightly stronger
margin `8 D Z < 1`, the protected range can be chosen no larger than the base
CRT period plus the explicit additive endpoint cost.  Exposing this upper bound
is what permits a later lacunary cutoff to dominate the entire search window. -/
theorem exists_bounded_finsetBlock_partialCenter_protected_budget
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K G H L J X r v : ℕ) (Block : Finset ℕ) (hKG : K < G) (hGH : G ≤ H)
    (hL : L < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J)
    (hnoDoubleOutside : ∀ j, K < j → j < G → j ∉ Block →
      n j ≠ 2 * n K)
    (hdensity :
      let A := n K - L
      let W := L + 1 + J
      let p := 4 * n K
      let sR := n K + L - r
      let Q := nearHalfOutsideBlockCenterReducedModuli n K G W A X p L sR Block
      let S := centerPrimeFactors Q
      let D := (S.card + 1) * (S.card + 2)
      (8 : ℝ) * D *
        (W ^ 2 * (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
          W * n K * (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹))) < 1) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let C0 := nearHalfOutsideBlockCenterConditions n K G W A X p L sR Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    let Q := nearHalfOutsideBlockCenterReducedModuli n K G W A X p L sR Block
    let S := centerPrimeFactors Q
    let D := (S.card + 1) * (S.card + 2)
    let Z₁ := (laterPositionRange K H).card
    let Z₂ := (Finset.Ico G H).card
    ∃ M R : ℕ,
      0 < M ∧ M = ∏ z ∈ S, z ∧ 0 < R ∧
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      R ≤ M + 2 * D * W * (Z₁ + Z₂) := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let C0 := nearHalfOutsideBlockCenterConditions n K G W A X p L sR Block
  let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
  let Q := nearHalfOutsideBlockCenterReducedModuli n K G W A X p L sR Block
  let S := centerPrimeFactors Q
  let D := (S.card + 1) * (S.card + 2)
  let Z₁ := (laterPositionRange K H).card
  let Z₂ := (Finset.Ico G H).card
  let sigma₁ : ℝ := ∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)
  let sigma₂ : ℝ := ∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)
  have hdensity' : (8 : ℝ) * D *
      (W ^ 2 * sigma₁ + W * n K * sigma₂) < 1 := by
    simpa [A, W, p, sR, Q, S, D, sigma₁, sigma₂] using hdensity
  obtain ⟨M, hM, hMeq, hprotected⟩ :=
    exists_exact_scaled_polynomially_many_nearHalf_outsideBlock_candidates
      n hpos hmono K G L J X r v Block hKG hL hX hv hrUpper
        hsRWindow hnoDoubleOutside
  have hDpos : 0 < D := by dsimp [D]; positivity
  let delta : ℝ := 2 - 8 * D *
    (W ^ 2 * sigma₁ + W * n K * sigma₂)
  have hdeltaOne : 1 < delta := by
    dsimp [delta]
    nlinarith
  have hdelta : 0 < delta := lt_trans (by norm_num) hdeltaOne
  have hden : 0 < delta * (M : ℝ) :=
    mul_pos hdelta (by exact_mod_cast hM)
  let E : ℕ := 2 * D * W * (Z₁ + Z₂)
  let q : ℝ := (E : ℝ) / (delta * (M : ℝ))
  let T : ℕ := ⌊q⌋₊ + 1
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by positivity) hden.le
  have hqT : q < (T : ℝ) := by
    dsimp [T]
    simpa using (Nat.lt_floor_add_one q)
  have hTpos : 0 < T := by dsimp [T]; omega
  let R := T * M
  have hRpos : 0 < R := mul_pos hTpos hM
  have hendpoint : (E : ℝ) < delta * (R : ℝ) := by
    have hm : (E : ℝ) < (T : ℝ) * (delta * (M : ℝ)) := by
      apply (div_lt_iff₀ hden).mp
      simpa [q] using hqT
    calc
      (E : ℝ) < (T : ℝ) * (delta * (M : ℝ)) := hm
      _ = delta * (R : ℝ) := by
        dsimp [R]
        push_cast
        ring
  have hRbound : R ≤ M + E := by
    have hfloor : ((⌊q⌋₊ : ℕ) : ℝ) ≤ q := Nat.floor_le hqnonneg
    have hTle : (T : ℝ) ≤ q + 1 := by
      dsimp [T]
      push_cast
      linarith
    have hqM : q * (M : ℝ) = (E : ℝ) / delta := by
      dsimp [q]
      field_simp
    have hdivle : (E : ℝ) / delta ≤ (E : ℝ) := by
      apply (div_le_iff₀ hdelta).mpr
      have hEnonneg : (0 : ℝ) ≤ E := by positivity
      nlinarith
    have hreal : (R : ℝ) ≤ (M + E : ℕ) := by
      calc
        (R : ℝ) = (T : ℝ) * (M : ℝ) := by simp [R]
        _ ≤ (q + 1) * (M : ℝ) := by gcongr
        _ = q * (M : ℝ) + (M : ℝ) := by ring
        _ = (E : ℝ) / delta + (M : ℝ) := by rw [hqM]
        _ ≤ (E : ℝ) + (M : ℝ) := by gcongr
        _ = (M + E : ℕ) := by push_cast; ring
    exact_mod_cast hreal
  let B := ∑ u ∈ O, (R / (twoWindowModulus n u /
    (twoWindowModulus n u).gcd p) + 1)
  have hBnat : B ≤
      2 * W * ∑ j ∈ laterPositionRange K H,
        ((R * (4 * W)) / n j + 1) +
      2 * W * ∑ j ∈ Finset.Ico G H,
        ((R * (4 * n K)) / n j + 1) := by
    dsimp [B]
    exact finsetBlock_partialCenter_offBudget_le n hpos K G H L J X r v R Block
      hKG hGH hL hX hrUpper hsRWindow
  have hsum₁ := cast_sum_nat_div_add_one_le
    (laterPositionRange K H) n (fun j hj => hpos j) (R * (4 * W))
  have hsum₂ := cast_sum_nat_div_add_one_le
    (Finset.Ico G H) n (fun j hj => hpos j) (R * (4 * n K))
  have hBreal : (B : ℝ) ≤
      8 * (R : ℝ) *
          (W ^ 2 * sigma₁ + W * n K * sigma₂) +
        2 * W * (Z₁ + Z₂) := by
    have hc : (B : ℝ) ≤
        ((2 * W * ∑ j ∈ laterPositionRange K H,
            ((R * (4 * W)) / n j + 1) +
          2 * W * ∑ j ∈ Finset.Ico G H,
            ((R * (4 * n K)) / n j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hBnat
    push_cast at hc
    have hsum₁' :
        ((∑ j ∈ laterPositionRange K H,
          ((R * (4 * W)) / n j + 1) : ℕ) : ℝ) ≤
          (R * (4 * W) : ℕ) * sigma₁ + Z₁ := by
      simpa [sigma₁, Z₁] using hsum₁
    have hsum₂' :
        ((∑ j ∈ Finset.Ico G H,
          ((R * (4 * n K)) / n j + 1) : ℕ) : ℝ) ≤
          (R * (4 * n K) : ℕ) * sigma₂ + Z₂ := by
      simpa [sigma₂, Z₂] using hsum₂
    have hs1 :
        ((∑ j ∈ laterPositionRange K H,
          ((R * (4 * W)) / n j + 1) : ℕ) : ℝ) ≤
          (R : ℝ) * (4 * W : ℕ) * sigma₁ + Z₁ := by
      calc
        _ ≤ ((R * (4 * W) : ℕ) : ℝ) * sigma₁ + Z₁ := hsum₁'
        _ = (R : ℝ) * (4 * W : ℕ) * sigma₁ + Z₁ := by
          push_cast
          ring
    have hs2 :
        ((∑ j ∈ Finset.Ico G H,
          ((R * (4 * n K)) / n j + 1) : ℕ) : ℝ) ≤
          (R : ℝ) * (4 * n K : ℕ) * sigma₂ + Z₂ := by
      calc
        _ ≤ ((R * (4 * n K) : ℕ) : ℝ) * sigma₂ + Z₂ := hsum₂'
        _ = (R : ℝ) * (4 * n K : ℕ) * sigma₂ + Z₂ := by
          push_cast
          ring
    calc
      (B : ℝ) ≤
          (2 * W : ℕ) *
            ((∑ j ∈ laterPositionRange K H,
              ((R * (4 * W)) / n j + 1) : ℕ) : ℝ) +
          (2 * W : ℕ) *
            ((∑ j ∈ Finset.Ico G H,
              ((R * (4 * n K)) / n j + 1) : ℕ) : ℝ) := by
        simpa using hc
      _ ≤ (2 * W : ℕ) *
            ((R : ℝ) * (4 * W : ℕ) * sigma₁ + Z₁) +
          (2 * W : ℕ) *
            ((R : ℝ) * (4 * n K : ℕ) * sigma₂ + Z₂) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hs1 (by positivity))
          (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ = 8 * (R : ℝ) *
          (W ^ 2 * sigma₁ + W * n K * sigma₂) +
            2 * W * (Z₁ + Z₂) := by
        push_cast
        ring
  have hDBreal : (D * B : ℕ) < 2 * R := by
    have hmain : (D : ℝ) * (B : ℝ) < 2 * (R : ℝ) := by
      have hscaled := mul_le_mul_of_nonneg_left hBreal
        (show (0 : ℝ) ≤ D by positivity)
      dsimp [delta, E] at hendpoint
      push_cast at hendpoint hscaled
      nlinarith
    exact_mod_cast hmain
  have hprot := hprotected T
  have hBcard : B < (protectedCandidates C0 (twoWindowOffset A X)
      (twoWindowModulus n) p R).card := by
    have hchain : D * B < D *
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card := by
      calc
        D * B < 2 * R := hDBreal
        _ ≤ D * (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card := by
            simpa [D, R, S, Q, C0, A, W, p, sR] using hprot
    exact (Nat.mul_lt_mul_left hDpos).mp hchain
  refine ⟨M, R, hM, ?_, hRpos, hBcard, ?_⟩
  · simpa [S, Q, A, W, p, sR] using hMeq
  · simpa [E, D, W, Z₁, Z₂, S, Q, A, p, sR] using hRbound

end Research

/-!
# Explicit adaptive protected cutoff
-/

namespace Research

open scoped BigOperators

/-- The adaptive protected budget at any cutoff already known to dominate its
explicit affine range cost. -/
theorem finsetBlock_partialCenter_budget_at_affine_cutoff
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (K G B L J X r v H : ℕ) (Block : Finset ℕ) (hKG : K < G) (hB : 0 < B)
    (hvalues : ∀ j, K < j → j < G → n j ≤ B)
    (hL : L < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J)
    (hnoDoubleOutside : ∀ j, K < j → j < G → j ∉ Block →
      n j ≠ 2 * n K)
    (hdensity :
      let W := L + 1 + J
      let d := (laterPositionRange K G).card
      (8 : ℝ) * ((2 * d + 1) * (2 * d + 2) : ℕ) *
        (W ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1)
    (hGH : G ≤ H)
    (haffine :
      let A := n K - L
      let W := L + 1 + J
      let p := 4 * n K
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let Mmax := B ^ (2 * d)
      let U := A + p * Mmax + X + W
      let V := 4 * p * Dmax * W
      U + V * H < n H) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let C0 := nearHalfOutsideBlockCenterConditions n K G W A X p L sR Block
    ∃ R : ℕ, 0 < R ∧
      let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      A + p * R + X + W < n H := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let Q := nearHalfOutsideBlockCenterReducedModuli n K G W A X p L sR Block
  let S := centerPrimeFactors Q
  let d := (laterPositionRange K G).card
  let D := (S.card + 1) * (S.card + 2)
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := B ^ (2 * d)
  let U := A + p * Mmax + X + W
  let V := 4 * p * Dmax * W
  have haffine' : U + V * H < n H := by
    simpa [A, W, p, d, Dmax, Mmax, U, V] using haffine
  have hdensityH :
      let Q' := nearHalfOutsideBlockCenterReducedModuli n K G W A X p L sR Block
      let S' := centerPrimeFactors Q'
      let D' := (S'.card + 1) * (S'.card + 2)
      (8 : ℝ) * D' *
        (W ^ 2 * (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
          W * n K * (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹))) < 1 := by
    apply finsetBlock_partialCenter_density_eight_of_adaptive_bounds
      n hpos c hc hratio K G H W A X p L sR Block
    simpa [W, d] using hdensity
  obtain ⟨M, R, hM, hMeq, hR, hbudget, hRbound⟩ :=
    exists_bounded_finsetBlock_partialCenter_protected_budget
      n hpos hmono K G H L J X r v Block hKG hGH hL hX hv hrUpper
        hsRWindow hnoDoubleOutside hdensityH
  have hMle : M ≤ Mmax := by
    rw [hMeq]
    dsimp [Mmax]
    exact nearHalfOutsideBlock_centerPrime_product_le_threshold_pow
      n hpos K G W A X p L sR B Block hB hvalues
  have hDle : D ≤ Dmax := by
    have hScard : S.card ≤ 2 * d :=
      nearHalfOutsideBlock_centerPrimeFactors_card_le
        n K G W A X p L sR Block
    dsimp [D, Dmax]
    exact Nat.mul_le_mul (Nat.add_le_add_right hScard 1)
      (Nat.add_le_add_right hScard 2)
  have hZ₁ : (laterPositionRange K H).card ≤ H := by
    calc
      (laterPositionRange K H).card ≤ (Finset.range H).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = H := Finset.card_range H
  have hZ₂ : (Finset.Ico G H).card ≤ H := by
    have hcard : (Finset.Ico G H).card = H - G := by simp
    omega
  have hZsum : (laterPositionRange K H).card +
      (Finset.Ico G H).card ≤ 2 * H := by omega
  have hendpointCost :
      2 * D * W * ((laterPositionRange K H).card +
        (Finset.Ico G H).card) ≤ 4 * Dmax * W * H := by
    calc
      2 * D * W * ((laterPositionRange K H).card +
          (Finset.Ico G H).card) ≤
          2 * Dmax * W * (2 * H) := by gcongr
      _ = 4 * Dmax * W * H := by ring
  have hRcoarse : R ≤ Mmax + 4 * Dmax * W * H := by
    calc
      R ≤ M + 2 * D * W * ((laterPositionRange K H).card +
          (Finset.Ico G H).card) := by
            simpa [D, S, Q, A, W, p, sR] using hRbound
      _ ≤ Mmax + 4 * Dmax * W * H :=
        Nat.add_le_add hMle hendpointCost
  have hcut : A + p * R + X + W < n H := by
    have hcost : A + p * R + X + W ≤ U + V * H := by
      calc
        A + p * R + X + W ≤
            A + p * (Mmax + 4 * Dmax * W * H) + X + W := by
          gcongr
        _ = U + V * H := by
          dsimp [U, V]
          ring
    exact hcost.trans_lt haffine'
  refine ⟨R, hR, ?_⟩
  simpa [A, W, p, sR] using And.intro hbudget hcut


end Research

/-!
# Logarithmic-size adaptive protected cutoff
-/

namespace Research

open scoped BigOperators

/-- F-098 with F-100's logarithmic affine cutoff.  The exposed `H` is small
enough for the quadratic norm caps to be dominated by sublinear coefficient
windows. -/
theorem exists_logarithmic_finsetBlock_partialCenter_budget
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (K G B L J X r v : ℕ) (Block : Finset ℕ) (hKG : K < G) (hB : 0 < B)
    (hvalues : ∀ j, K < j → j < G → n j ≤ B)
    (hL : L < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J)
    (hnoDoubleOutside : ∀ j, K < j → j < G → j ∉ Block →
      n j ≠ 2 * n K)
    (hdensity :
      let W := L + 1 + J
      let d := (laterPositionRange K G).card
      (8 : ℝ) * ((2 * d + 1) * (2 * d + 2) : ℕ) *
        (W ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let d := (laterPositionRange K G).card
    let Dmax := (2 * d + 1) * (2 * d + 2)
    let Mmax := B ^ (2 * d)
    let U := A + p * Mmax + X + W
    let V := 4 * p * Dmax * W
    let A₀ := U + V * G
    let B₀ := V * q
    let N := A₀ + B₀ + 1
    let t := Nat.clog 2 N
    let H := G + q * (4 * t + 4)
    let C0 := nearHalfOutsideBlockCenterConditions n K G W A X p L sR Block
    ∃ R : ℕ, 0 < R ∧
      let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      A + p * R + X + W < n H := by
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let d := (laterPositionRange K G).card
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := B ^ (2 * d)
  let U := A + p * Mmax + X + W
  let V := 4 * p * Dmax * W
  let A₀ := U + V * G
  let B₀ := V * q
  let N := A₀ + B₀ + 1
  let t := Nat.clog 2 N
  let H := G + q * (4 * t + 4)
  have hAff := logarithmic_ratio_cutoff_dominating_affine
    n hpos c hc hratio q hq G U V
  have hGH : G ≤ H := by omega
  have haffine : U + V * H < n H := by
    simpa [A₀, B₀, N, t, H] using hAff.2
  exact finsetBlock_partialCenter_budget_at_affine_cutoff
    n hpos hmono c hc hratio K G B L J X r v H Block hKG hB hvalues
      hL hX hv hrUpper hsRWindow hnoDoubleOutside hdensity hGH
      (by simpa [A, W, p, d, Dmax, Mmax, U, V] using haffine)

end Research

/-!
# Logarithmic protected cutoff for a finite target block and mismatch word
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- Finite-block analogue of the logarithmic protected pair contradiction.
The sieve geometry uses a symmetric near-half radius `w`, while the transported
target word may have an arbitrary finite central block inside that same window. -/
theorem logarithmic_adaptive_finsetBlock_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (K G Bval w X r v : ℕ) (Block : Finset ℕ)
    (L Bword J : ℕ) (η : ℝ)
    (hKG : K < G) (hBval : 0 < Bval)
    (hvalues : ∀ j, K < j → j < G → n j ≤ Bval)
    (hw : w < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + w)
    (hsRWindow : n K + w - r < w + 1 + w)
    (hKB : K ∈ Block) (hBlockUpperG : ∀ k ∈ Block, k < G)
    (hnoDoubleOutside : ∀ j, K < j → j < G → j ∉ Block →
      n j ≠ 2 * n K)
    (hprefix : sharpPrefixPeriod n K ∣ X)
    (hblockPeriod : ∀ k ∈ Block, fibLambertPeriod (n k) ∣ 4 * n K)
    (hspan : L + Bword + J = w + 1 + w)
    (htargetPre : ∀ s < L,
      selectedPositionFinsetCoeff n Block (n K - w + s + X) =
        selectedPositionFinsetCoeff n Block (n K - w + s))
    (htargetBlockLower : η ≤
      |∑ s ∈ Finset.range Bword,
        ((selectedPositionFinsetCoeff n Block
              (n K - w + L + s + X) -
          selectedPositionFinsetCoeff n Block
              (n K - w + L + s) : ℤ) : ℝ) *
            (φ⁻¹) ^ s|)
    (htargetPost : ∀ s < J,
      selectedPositionFinsetCoeff n Block
          (n K - w + L + Bword + s + X) =
        selectedPositionFinsetCoeff n Block
          (n K - w + L + Bword + s))
    (hdensity :
      let W := w + 1 + w
      let d := (laterPositionRange K G).card
      (8 : ℝ) * ((2 * d + 1) * (2 * d + 2) : ℕ) *
        (W ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          W * n K * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1)
    (hpostCap :
      let A := n K - w
      let W := w + 1 + w
      let p := 4 * n K
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let Mmax := Bval ^ (2 * d)
      let U := A + p * Mmax + X + W
      let V := 4 * p * Dmax * W
      let A₀ := U + V * G
      let B₀ := V * q
      let N := A₀ + B₀ + 1
      let t := Nat.clog 2 N
      let H := G + q * (4 * t + 4)
      (φ⁻¹) ^ (Bword + J) * (2 * cutoffTailCap H) < η)
    (hpreCap :
      let A := n K - w
      let W := w + 1 + w
      let p := 4 * n K
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let Mmax := Bval ^ (2 * d)
      let U := A + p * Mmax + X + W
      let V := 4 * p * Dmax * W
      let A₀ := U + V * G
      let B₀ := V * q
      let N := A₀ + B₀ + 1
      let t := Nat.clog 2 N
      let H := G + q * (4 * t + 4)
      (φ⁻¹) ^ L * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  classical
  let A := n K - w
  let W := w + 1 + w
  let p := 4 * n K
  let sR := n K + w - r
  let d := (laterPositionRange K G).card
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := Bval ^ (2 * d)
  let U := A + p * Mmax + X + W
  let V := 4 * p * Dmax * W
  let A₀ := U + V * G
  let B₀ := V * q
  let N := A₀ + B₀ + 1
  let t := Nat.clog 2 N
  let H := G + q * (4 * t + 4)
  let C0 := nearHalfOutsideBlockCenterConditions
    n K G W A X p w sR Block
  let O := compatibleOutsideTwoWindowConditions
    n K H W A X p Block \ C0
  have hcert := exists_logarithmic_finsetBlock_partialCenter_budget
    n hpos hmono c hc hratio q hq K G Bval w w X r v Block
      hKG hBval hvalues hw hX hv hrUpper hsRWindow
      hnoDoubleOutside hdensity
  change ∃ R : ℕ, 0 < R ∧
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      A + p * R + X + W < n H at hcert
  obtain ⟨R, hR, hbudget, hcut⟩ := hcert
  have hA : 0 < A := by dsimp [A]; omega
  have hGH : G ≤ H := by dsimp [H]; omega
  have hKH : K < H := lt_of_lt_of_le hKG hGH
  have hperiod : ∀ k < K, fibLambertPeriod (n k) ∣ X := by
    intro k hk
    exact dvd_trans (fibLambertPeriod_dvd_sharpPrefixPeriod n hk) hprefix
  have hBlockUpperH : ∀ k ∈ Block, k < H := by
    intro k hk
    exact (hBlockUpperG k hk).trans_le hGH
  have hCsub : C0 ⊆
      compatibleOutsideTwoWindowConditions n K H W A X p Block := by
    intro u hu
    have huOld := (Finset.mem_filter.mp hu).1
    have huNotBlock := (Finset.mem_filter.mp hu).2
    have huG := (Finset.mem_filter.mp huOld).1
    have huCenter := (Finset.mem_filter.mp huOld).2
    have huGdata := Finset.mem_filter.mp huG
    apply Finset.mem_filter.mpr
    refine ⟨?_, huGdata.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, huNotBlock⟩
    have huOuter := Finset.mem_product.mp huGdata.1
    have huInner := Finset.mem_product.mp huOuter.1
    have hjData := Finset.mem_filter.mp huInner.1
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, huInner.2⟩, huOuter.2⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le
      (Finset.mem_range.mp hjData.1) hGH), hjData.2⟩
  have hpartition : C0 ∪ O =
      compatibleOutsideTwoWindowConditions n K H W A X p Block :=
    Finset.union_sdiff_of_subset hCsub
  have hnorm := uniform_finsetBlock_finiteMismatch_pair_norm_bounds_of_cutoff
    n hpos hmono qden Tconj η H L Bword J A X p R
      (by dsimp [p]; omega)
      (by simpa [W, hspan] using hcut)
      (by simpa [A, W, p, d, Dmax, Mmax, U, V, A₀, B₀, N, t, H]
        using hpostCap)
      (by simpa [A, W, p, d, Dmax, Mmax, U, V, A₀, B₀, N, t, H]
        using hpreCap)
  exact finsetBlock_protected_finiteMismatchBlock_pair_contradiction
    n hpos hmono qden hqden T Tconj hsum htotal
      K H L Bword J A X p R Block η hA hKH hKB hBlockUpperH
      hperiod hblockPeriod
      (by simpa [A] using htargetPre)
      (by simpa [A] using htargetBlockLower)
      (by simpa [A] using htargetPost)
      C0 O (by simpa [W, hspan] using hpartition) hbudget
      (by simpa [W, hspan] using hcut) hnorm.1 hnorm.2

end Research

/-!
# Singleton and exact-double target blocks
-/

namespace Research

lemma fibLambertPeriod_dvd_four_mul (a : ℕ) :
    fibLambertPeriod a ∣ 4 * a := by
  unfold fibLambertPeriod
  split_ifs
  · exact ⟨2, by ring⟩
  · exact dvd_rfl

lemma selectedPositionFinsetCoeff_singleton
    (n : ℕ → ℕ) (K m : ℕ) :
    selectedPositionFinsetCoeff n {K} m =
      fibLambertCoeff (n K) m := by
  simp [selectedPositionFinsetCoeff]

lemma selectedPositionFinsetCoeff_pair_eq_dyadicChain_two
    (n : ℕ → ℕ) (K j m : ℕ) (hKj : K < j)
    (hj : n j = 2 * n K) :
    selectedPositionFinsetCoeff n {K, j} m =
      dyadicChainCoeff (n K) 2 m := by
  have hKne : K ∉ ({j} : Finset ℕ) := by simp [ne_of_lt hKj]
  unfold selectedPositionFinsetCoeff dyadicChainCoeff
  rw [Finset.sum_insert hKne]
  simp [hj, Finset.sum_range_succ]
  congr 1
  omega

lemma singleton_period_dvd_four_root
    (n : ℕ → ℕ) (K : ℕ) :
    ∀ k ∈ ({K} : Finset ℕ),
      fibLambertPeriod (n k) ∣ 4 * n K := by
  intro k hk
  have hkEq : k = K := Finset.mem_singleton.mp hk
  subst k
  exact fibLambertPeriod_dvd_four_mul (n K)

lemma pair_period_dvd_four_root
    (n : ℕ → ℕ) (K j : ℕ) (hj : n j = 2 * n K) :
    ∀ k ∈ ({K, j} : Finset ℕ),
      fibLambertPeriod (n k) ∣ 4 * n K := by
  intro k hk
  rcases Finset.mem_insert.mp hk with hkEq | hk
  · subst k
    exact fibLambertPeriod_dvd_four_mul (n K)
  · have hkEq : k = j := Finset.mem_singleton.mp hk
    subst k
    rw [hj]
    have heven : Even (2 * n K) := ⟨n K, by ring⟩
    rw [fibLambertPeriod, if_pos heven]
    exact ⟨1, by ring⟩

end Research

/-!
# A deliberately nonexact near-half prefix-period multiple
-/

namespace Research

/-- If the gcd step is strictly shorter than `n`, one can choose a multiple of
`P` in the lower half modulo `4n`, at positive distance at most one gcd step
from `n`.  When the nearest point is exactly `n`, take the next lattice point. -/
theorem exists_nonexact_nearHalf_evenQuotient_multiplier
    (P n : ℕ) (hn : 0 < n)
    (hglt : (4 * n).gcd P < n) :
    let g := (4 * n).gcd P
    ∃ X r v : ℕ,
      P ∣ X ∧ X < (4 * n) * P ∧
      X = r + (2 * n) * v ∧ Even v ∧
      0 < r ∧ r < 2 * n ∧ r ≠ n ∧
      r.dist n ≤ g := by
  let M := 4 * n
  let g := M.gcd P
  have hndvd : ¬2 * n ∣ P := by
    intro hd
    have htwoM : 2 * n ∣ M := by dsimp [M]; exact ⟨2, by ring⟩
    have htwoG : 2 * n ∣ g := by
      dsimp [g]
      exact Nat.dvd_gcd htwoM hd
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left P (by dsimp [M]; omega)
    have := Nat.le_of_dvd hgpos htwoG
    change g < n at hglt
    omega
  obtain ⟨X, r, v, hPX, hXbound, hX, hv, hrpos, hrlt, hnear⟩ :=
    exists_nearHalf_evenQuotient_multiplier P n hn hndvd
  by_cases hrne : r ≠ n
  · refine ⟨X, r, v, hPX, hXbound, hX, hv, hrpos, hrlt, hrne, ?_⟩
    omega
  · have hrEq : r = n := not_ne_iff.mp hrne
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left P (by dsimp [g, M]; omega)
    have hgM : g ∣ M := Nat.gcd_dvd_left M P
    have hgP : g ∣ P := Nat.gcd_dvd_right M P
    have hgn : g ∣ n := by
      rw [← hrEq]
      have hrmod : r = X % M := by
        obtain ⟨z, hz⟩ := hv
        rw [hX, hz, show 2 * n * (z + z) = M * z by
          dsimp [M]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        exact hrlt.trans (by dsimp [M]; omega)
      rw [hrmod]
      have hgX : g ∣ X := dvd_trans hgP hPX
      have hgTerm : g ∣ M * (X / M) := dvd_mul_of_dvd_left hgM _
      have hx := Nat.mod_add_div X M
      rw [← hx] at hgX
      exact (Nat.dvd_add_iff_left hgTerm).mpr hgX
    let q := M / g
    let P' := P / g
    let a := n / g
    let k := a + 1
    have hMFactor : g * q = M := by
      dsimp [q]
      exact Nat.mul_div_cancel' hgM
    have hPFactor : g * P' = P := by
      dsimp [P']
      exact Nat.mul_div_cancel' hgP
    have hnFactor : g * a = n := by
      dsimp [a]
      exact Nat.mul_div_cancel' hgn
    have hqpos : 0 < q := by
      dsimp [q]
      exact Nat.div_pos (Nat.gcd_le_left P (by dsimp [M]; omega)) hgpos
    have hcop : P'.Coprime q := by
      have hc := Nat.coprime_div_gcd_div_gcd (m := M) (n := P) hgpos
      exact hc.symm
    have hkpos : 0 < k := by dsimp [k]; exact Nat.succ_pos a
    have hklt : k < q := by
      have hqeq : g * q = g * (4 * a) := by
        calc
          g * q = M := hMFactor
          _ = 4 * n := rfl
          _ = 4 * (g * a) := by rw [hnFactor]
          _ = g * (4 * a) := by ring
      have hqeq' : q = 4 * a := Nat.mul_left_cancel hgpos hqeq
      dsimp [k]
      omega
    obtain ⟨u, huq, hu⟩ :=
      Nat.exists_mul_mod_eq_of_coprime k hcop (Nat.ne_of_gt hqpos)
    have hkmod : k % q = k := Nat.mod_eq_of_lt hklt
    rw [hkmod] at hu
    let r' := g * k
    let X' := P * u
    have hr'mod : r' = X' % M := by
      dsimp [r', X']
      rw [← hPFactor, ← hMFactor, mul_assoc, Nat.mul_mod_mul_left, hu]
    have hr'eq : r' = n + g := by dsimp [r', k]; rw [← hnFactor]; ring
    have hr'pos : 0 < r' := by rw [hr'eq]; omega
    have hr'lt : r' < 2 * n := by
      rw [hr'eq]
      change g < n at hglt
      omega
    let z := X' / M
    let v' := X' / (2 * n)
    have hdecomp : X' = r' + (2 * n) * (z * 2) := by
      have hx := Nat.mod_add_div X' M
      rw [← hr'mod] at hx
      calc
        X' = r' + M * (X' / M) := hx.symm
        _ = r' + (2 * n) * (z * 2) := by dsimp [M, z]; ring
    have hv' : v' = z * 2 := by
      dsimp [v']
      rw [hdecomp, Nat.add_mul_div_left r' (z * 2) (by omega : 0 < 2 * n),
        Nat.div_eq_of_lt hr'lt]
      simp
    have hPne : P ≠ 0 := by
      intro hP0
      apply hndvd
      rw [hP0]
      exact dvd_zero _
    have hPpos : 0 < P := Nat.pos_of_ne_zero hPne
    have hqM : q ≤ M := Nat.div_le_self M g
    have hX'bound : X' < (4 * n) * P := by
      dsimp [X', M] at hqM ⊢
      nlinarith
    refine ⟨X', r', v', ⟨u, rfl⟩, hX'bound, ?_, ?_, hr'pos,
      hr'lt, ?_, ?_⟩
    · rw [hdecomp, hv']
    · rw [hv']
      exact ⟨z, by ring⟩
    · rw [hr'eq]
      omega
    · have hdist : r'.dist n = g := by
        rw [hr'eq, Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rw [hdist]

end Research

/-!
# Favorable gate for a singleton or its exact-double pair
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

private lemma invPhi_pow_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (φ⁻¹ : ℝ) ^ b ≤ (φ⁻¹ : ℝ) ^ a := by
  have hr0 : 0 ≤ (φ⁻¹ : ℝ) := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hrle : (φ⁻¹ : ℝ) ≤ 1 :=
    (inv_le_one₀ Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio.le
  exact pow_le_pow_of_le_one hr0 hrle hab

/-- In a favorable polynomial window, a deliberately nonexact near-half shift
contradicts a scaled golden total whether or not the target's exact double is
selected: exempt the singleton in the first case and the root/double pair in
the second.  Radius `3w` leaves at least `w` clear coefficients on both sides
of the pair's two-spike cluster. -/
theorem favorable_nonexact_doublePair_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q)
    (K w X r v : ℕ) (hwpos : 0 < w) (hsmall : 6 * w < n K)
    (hPX : sharpPrefixPeriod n K ∣ X)
    (hXbound : X < (4 * n K) * sharpPrefixPeriod n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrlt : r < 2 * n K)
    (hrne : r ≠ n K) (hdist : r.dist (n K) < 2 * w)
    (hfirst :
      let a := 3 * w
      let W := a + 1 + a
      (5184 : ℝ) * q ^ 2 *
        (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < n K)
    (hsecond :
      let a := 3 * w
      let W := a + 1 + a
      (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < W ^ 5)
    (hcaps :
      let a := 3 * w
      let W := a + 1 + a
      let P := sharpPrefixPeriod n K
      let Bval := n K * W ^ 8
      let Qpos := 8 * q * W
      ∀ X G,
        X < (4 * n K) * P →
        G ≤ K + Qpos →
        (laterPositionRange K G).card ≤ Qpos →
        let H := adaptiveLogCutoffPosition n K G Bval a a X q
        (φ⁻¹) ^ w * (2 * cutoffTailCap H) < 1 - φ⁻¹ ∧
        (φ⁻¹) ^ w * (2 * cutoffTailCap H) *
          (2 * cutoffConjugateCap Tconj H) <
          (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  classical
  let a := 3 * w
  let W := a + 1 + a
  let P := sharpPrefixPeriod n K
  let Bval := n K * W ^ 8
  let Qpos := 8 * q * W
  let η : ℝ := 1 - φ⁻¹
  have hapos : 0 < a := by dsimp [a]; omega
  have hWpos : 0 < W := by dsimp [W]; omega
  have hηpos : 0 < η := by
    dsimp [η]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  have haN : a < n K := by dsimp [a]; omega
  have hWr : a < r := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · rw [Nat.dist_eq_sub_of_le hrn.le] at hdist
      dsimp [a]
      omega
    · dsimp [a]
      omega
  have hrW : r + a < 2 * n K := by
    rcases lt_or_gt_of_ne hrne with hrn | hnr
    · dsimp [a]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hnr.le] at hdist
      dsimp [a]
      omega
  have hrUpper : r ≤ n K + a := by
    rcases le_total r (n K) with hrn | hnr
    · omega
    · rw [Nat.dist_eq_sub_of_le_right hnr] at hdist
      dsimp [a]
      omega
  have hsRWindow : n K + a - r < a + 1 + a := by
    rcases le_total r (n K) with hrn | hnr
    · rw [show n K + a - r = a + (n K - r) by omega]
      rw [Nat.dist_eq_sub_of_le hrn] at hdist
      dsimp [a]
      omega
    · have : n K + a - r ≤ a := by omega
      omega
  obtain ⟨G, hKG, hBG, hvalues, hGbound, hdBound⟩ :=
    exists_polynomial_threshold_package
      n hpos hmono c hc hratio q hq K W hWpos
  let d := (laterPositionRange K G).card
  have hBvalPos : 0 < Bval := by
    dsimp [Bval]
    exact mul_pos (hpos K) (pow_pos hWpos _)
  have hsimple := polynomial_threshold_simple_density_of_bounds
    c hc q W (n K) hqpos hWpos (hpos K)
      (by simpa [a, W] using hfirst)
      (by simpa [a, W] using hsecond)
  have hdensity := adaptive_density_of_polynomial_threshold
    n hpos c hc q K G W d hWpos
      (by simpa [d, Qpos] using hdBound)
      (by simpa [Bval] using hBG)
      (by simpa [Bval, Qpos] using hsimple)
  have hcap := hcaps X G
    (by simpa [P] using hXbound)
    (by simpa [Qpos] using hGbound)
    (by simpa [Qpos, d] using hdBound)
  have htwoB : 2 * n K ≤ Bval := by
    have hWge : 2 ≤ W := by dsimp [W, a]; omega
    have hWtwo : 2 ≤ W ^ 8 :=
      (show 2 ≤ 2 ^ 8 by norm_num).trans (Nat.pow_le_pow_left hWge 8)
    dsimp [Bval]
    simpa [mul_comm] using Nat.mul_le_mul_left (n K) hWtwo
  by_cases hdouble : ∃ j, K < j ∧ n j = 2 * n K
  · obtain ⟨j, hKj, hj⟩ := hdouble
    have hjG : j < G := by
      apply (hmono.lt_iff_lt).mp
      rw [hj]
      exact htwoB.trans_lt hBG
    let Block : Finset ℕ := {K, j}
    have hKB : K ∈ Block := by simp [Block]
    have hBlockUpper : ∀ k ∈ Block, k < G := by
      intro k hk
      simp only [Block, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hKG
      · exact hjG
    have hnoOutside : ∀ l, K < l → l < G → l ∉ Block →
        n l ≠ 2 * n K := by
      intro l hKl hlG hlB hl
      have hlj : l = j := hmono.injective (hl.trans hj.symm)
      apply hlB
      simp [Block, hlj]
    obtain ⟨L, Bword, J, hspan, hBword, hLbound, hJbound,
        hpreChain, hblockChain, hpostChain⟩ :=
      exists_dyadicChain_finiteMismatchBlock_of_close_nearHalf
        (n K) 2 a X r v (hpos K) (by omega) haN hX hv
          hWr hrW hrne (by dsimp [a]; omega)
    have hcoeff (m : ℕ) :
        selectedPositionFinsetCoeff n Block m =
          dyadicChainCoeff (n K) 2 m := by
      exact selectedPositionFinsetCoeff_pair_eq_dyadicChain_two
        n K j m hKj hj
    have hLw : w ≤ L := by
      dsimp [a] at hLbound
      omega
    have hJw : w ≤ J := by
      dsimp [a] at hJbound
      omega
    have hpostPow : (φ⁻¹ : ℝ) ^ (Bword + J) ≤ φ⁻¹ ^ w :=
      invPhi_pow_le_of_le (by omega)
    have hprePow : (φ⁻¹ : ℝ) ^ L ≤ φ⁻¹ ^ w :=
      invPhi_pow_le_of_le hLw
    have htailNonneg : 0 ≤ 2 * cutoffTailCap
        (adaptiveLogCutoffPosition n K G Bval a a X q) := by
      have := cutoffTailCap_nonneg
        (adaptiveLogCutoffPosition n K G Bval a a X q)
      positivity
    have hconjNonneg : 0 ≤ 2 * cutoffConjugateCap Tconj
        (adaptiveLogCutoffPosition n K G Bval a a X q) := by
      have := cutoffConjugateCap_nonneg Tconj
        (adaptiveLogCutoffPosition n K G Bval a a X q)
      positivity
    apply logarithmic_adaptive_finsetBlock_pair_contradiction
      n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
        q hq K G Bval a X r v Block L Bword J η hKG hBvalPos
        hvalues haN hX hv hrUpper hsRWindow hKB hBlockUpper hnoOutside
        hPX (pair_period_dvd_four_root n K j hj)
        (by dsimp [W, a]; omega)
    · intro s hs
      simpa [hcoeff] using hpreChain s hs
    · simpa [hcoeff, η] using hblockChain
    · intro s hs
      simpa [hcoeff] using hpostChain s hs
    · simpa [W, d] using hdensity
    · dsimp only
      calc
        (φ⁻¹) ^ (Bword + J) *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) ≤
          (φ⁻¹) ^ w *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) :=
            mul_le_mul_of_nonneg_right hpostPow htailNonneg
        _ < η := by simpa [η, P, W, Bval, Qpos, a, d] using hcap.1
    · dsimp only
      have hfirstNonneg : 0 ≤ (φ⁻¹ : ℝ) ^ L *
          (2 * cutoffTailCap
            (adaptiveLogCutoffPosition n K G Bval a a X q)) := by
        positivity
      calc
        (φ⁻¹) ^ L *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) *
            (2 * cutoffConjugateCap Tconj
              (adaptiveLogCutoffPosition n K G Bval a a X q)) ≤
          (φ⁻¹) ^ w *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) *
            (2 * cutoffConjugateCap Tconj
              (adaptiveLogCutoffPosition n K G Bval a a X q)) := by
            gcongr
        _ < (((qden : ℕ) : ℝ)⁻¹) ^ 2 := by
          simpa [P, W, Bval, Qpos, a, d] using hcap.2
  · let Block : Finset ℕ := {K}
    have hKB : K ∈ Block := by simp [Block]
    have hBlockUpper : ∀ k ∈ Block, k < G := by
      intro k hk
      have : k = K := by simpa [Block] using hk
      subst k
      exact hKG
    have hnoOutside : ∀ j, K < j → j < G → j ∉ Block →
        n j ≠ 2 * n K := by
      intro j hKj hjG hjB hj
      exact hdouble ⟨j, hKj, hj⟩
    have hrmod : r = X % (2 * n K) := by
      rw [hX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
    have htarget := target_component_sandwiched_pattern
      (n K) a a X r (hpos K) haN haN hrmod hWr hrW
    have hcoeff (m : ℕ) :
        selectedPositionFinsetCoeff n Block m =
          fibLambertCoeff (n K) m := by
      exact selectedPositionFinsetCoeff_singleton n K m
    let z : ℤ := selectedPositionFinsetCoeff n Block
          (n K - a + a + X) -
        selectedPositionFinsetCoeff n Block (n K - a + a)
    have hz : z ≠ 0 := by
      dsimp [z]
      exact sub_ne_zero.mpr (by simpa [hcoeff] using htarget.2.1)
    have hzone : (1 : ℝ) ≤ |(z : ℝ)| := by
      have hi := Int.one_le_abs hz
      exact_mod_cast hi
    have hηone : η ≤ 1 := by
      dsimp [η]
      have : 0 ≤ (φ⁻¹ : ℝ) := inv_nonneg.mpr Real.goldenRatio_pos.le
      linarith
    have hsingleLower : η ≤
        |∑ s ∈ Finset.range 1,
          ((selectedPositionFinsetCoeff n Block
                (n K - a + a + s + X) -
            selectedPositionFinsetCoeff n Block
                (n K - a + a + s) : ℤ) : ℝ) *
              (φ⁻¹) ^ s| := by
      simpa [z] using hηone.trans hzone
    have hpostPow : (φ⁻¹ : ℝ) ^ (1 + a) ≤ φ⁻¹ ^ w :=
      invPhi_pow_le_of_le (by dsimp [a]; omega)
    have hprePow : (φ⁻¹ : ℝ) ^ a ≤ φ⁻¹ ^ w :=
      invPhi_pow_le_of_le (by dsimp [a]; omega)
    have htailNonneg : 0 ≤ 2 * cutoffTailCap
        (adaptiveLogCutoffPosition n K G Bval a a X q) := by
      have := cutoffTailCap_nonneg
        (adaptiveLogCutoffPosition n K G Bval a a X q)
      positivity
    have hconjNonneg : 0 ≤ 2 * cutoffConjugateCap Tconj
        (adaptiveLogCutoffPosition n K G Bval a a X q) := by
      have := cutoffConjugateCap_nonneg Tconj
        (adaptiveLogCutoffPosition n K G Bval a a X q)
      positivity
    apply logarithmic_adaptive_finsetBlock_pair_contradiction
      n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
        q hq K G Bval a X r v Block a 1 a η hKG hBvalPos
        hvalues haN hX hv hrUpper hsRWindow hKB hBlockUpper hnoOutside
        hPX (singleton_period_dvd_four_root n K) (by rfl)
    · intro s hs
      simpa [hcoeff] using htarget.1 s hs
    · exact hsingleLower
    · intro s hs
      simpa [hcoeff] using htarget.2.2 s hs
    · simpa [W, d] using hdensity
    · dsimp only
      calc
        (φ⁻¹) ^ (1 + a) *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) ≤
          (φ⁻¹) ^ w *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) :=
            mul_le_mul_of_nonneg_right hpostPow htailNonneg
        _ < η := by simpa [η, P, W, Bval, Qpos, a, d] using hcap.1
    · dsimp only
      calc
        (φ⁻¹) ^ a *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) *
            (2 * cutoffConjugateCap Tconj
              (adaptiveLogCutoffPosition n K G Bval a a X q)) ≤
          (φ⁻¹) ^ w *
            (2 * cutoffTailCap
              (adaptiveLogCutoffPosition n K G Bval a a X q)) *
            (2 * cutoffConjugateCap Tconj
              (adaptiveLogCutoffPosition n K G Bval a a X q)) := by
            gcongr
        _ < (((qden : ℕ) : ℝ)⁻¹) ^ 2 := by
          simpa [P, W, Bval, Qpos, a, d] using hcap.2

end Research

/-!
# Exponential norm decay for a triple-radius favorable cutoff
-/

namespace Research

open Filter Topology Real goldenRatio

private lemma tripleWindowCutoff_add_one_le (q w : ℕ) :
    favorableWindowCutoffBound q (3 * w) + 1 ≤
      (60000 * (q + 5) ^ 5 + 1) * 4 ^ 40 * (w + 1) ^ 40 := by
  calc
    favorableWindowCutoffBound q (3 * w) + 1 ≤
        (60000 * (q + 5) ^ 5 + 1) * (3 * w + 1) ^ 40 :=
      favorableWindowCutoffBound_add_one_le q (3 * w)
    _ ≤ (60000 * (q + 5) ^ 5 + 1) *
        (4 * (w + 1)) ^ 40 := by gcongr; omega
    _ = (60000 * (q + 5) ^ 5 + 1) * 4 ^ 40 *
        (w + 1) ^ 40 := by rw [mul_pow]; ring

/-- Even with a cutoff sized for radius `3w`, one golden factor per original
`w` beats the polynomial principal cap. -/
theorem tendsto_tripleRadius_tailCap (q : ℕ) :
    Tendsto (fun w : ℕ =>
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (favorableWindowCutoffBound q (3 * w))))
      atTop (𝓝 0) := by
  let r : ℝ := φ⁻¹
  let A : ℝ := ((60000 * (q + 5) ^ 5 + 1) * 4 ^ 40 : ℕ)
  let C : ℝ := 2 * cutoffTailLinearConstant * A * r⁻¹
  let g : ℕ → ℝ := fun w =>
    C * ((w + 1 : ℕ) : ℝ) ^ 40 * r ^ (w + 1)
  have hrpos : 0 < r := by dsimp [r]; exact inv_pos.mpr Real.goldenRatio_pos
  have hr0 : 0 ≤ r := hrpos.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hg : Tendsto g atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 40 hr0 hr1
    have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst := hshift.const_mul C
    simpa [g, mul_assoc] using hconst
  apply squeeze_zero
  · intro w
    have ht := cutoffTailCap_nonneg (favorableWindowCutoffBound q (3 * w))
    positivity
  · intro w
    have hcap := cutoffTailCap_le_linear
      (favorableWindowCutoffBound q (3 * w))
    have hnat := tripleWindowCutoff_add_one_le q w
    have hcast :
        ((favorableWindowCutoffBound q (3 * w) : ℕ) : ℝ) + 1 ≤
          A * ((w + 1 : ℕ) : ℝ) ^ 40 := by
      dsimp [A]
      exact_mod_cast hnat
    have hlinear : cutoffTailCap (favorableWindowCutoffBound q (3 * w)) ≤
        cutoffTailLinearConstant * A * ((w + 1 : ℕ) : ℝ) ^ 40 := by
      calc
        _ ≤ cutoffTailLinearConstant *
            (((favorableWindowCutoffBound q (3 * w) : ℕ) : ℝ) + 1) := hcap
        _ ≤ cutoffTailLinearConstant *
            (A * ((w + 1 : ℕ) : ℝ) ^ 40) :=
          mul_le_mul_of_nonneg_left hcast cutoffTailLinearConstant_nonneg
        _ = cutoffTailLinearConstant * A *
            ((w + 1 : ℕ) : ℝ) ^ 40 := by ring
    have hrpow : 0 ≤ r ^ w := pow_nonneg hr0 _
    calc
      r ^ w * (2 * cutoffTailCap (favorableWindowCutoffBound q (3 * w))) ≤
        r ^ w * (2 * (cutoffTailLinearConstant * A *
          ((w + 1 : ℕ) : ℝ) ^ 40)) := by gcongr
      _ = C * ((w + 1 : ℕ) : ℝ) ^ 40 * r ^ (w + 1) := by
        dsimp [C]
        rw [pow_succ]
        field_simp [hrpos.ne']; ring
  · exact hg

/-- The same triple-radius cutoff is dominated by one golden factor per `w`
after multiplying principal and conjugate caps. -/
theorem tendsto_tripleRadius_normProduct (q : ℕ) (T : ℝ) :
    Tendsto (fun w : ℕ =>
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (favorableWindowCutoffBound q (3 * w))) *
        (2 * cutoffConjugateCap T
          (favorableWindowCutoffBound q (3 * w))))
      atTop (𝓝 0) := by
  let r : ℝ := φ⁻¹
  let A : ℝ := ((60000 * (q + 5) ^ 5 + 1) * 4 ^ 40 : ℕ)
  let C : ℝ := 4 * cutoffTailLinearConstant *
    cutoffConjugateLinearConstant T * A ^ 2 * r⁻¹
  let g : ℕ → ℝ := fun w =>
    C * ((w + 1 : ℕ) : ℝ) ^ 80 * r ^ (w + 1)
  have hrpos : 0 < r := by dsimp [r]; exact inv_pos.mpr Real.goldenRatio_pos
  have hr0 : 0 ≤ r := hrpos.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hg : Tendsto g atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 80 hr0 hr1
    have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst := hshift.const_mul C
    simpa [g, mul_assoc] using hconst
  apply squeeze_zero
  · intro w
    have ht := cutoffTailCap_nonneg (favorableWindowCutoffBound q (3 * w))
    have hc := cutoffConjugateCap_nonneg T
      (favorableWindowCutoffBound q (3 * w))
    positivity
  · intro w
    have ht := cutoffTailCap_le_linear
      (favorableWindowCutoffBound q (3 * w))
    have hc := cutoffConjugateCap_le_linear T
      (favorableWindowCutoffBound q (3 * w))
    have hnat := tripleWindowCutoff_add_one_le q w
    have hcast :
        ((favorableWindowCutoffBound q (3 * w) : ℕ) : ℝ) + 1 ≤
          A * ((w + 1 : ℕ) : ℝ) ^ 40 := by
      dsimp [A]
      exact_mod_cast hnat
    have ht' : cutoffTailCap (favorableWindowCutoffBound q (3 * w)) ≤
        cutoffTailLinearConstant * A * ((w + 1 : ℕ) : ℝ) ^ 40 := by
      calc
        _ ≤ cutoffTailLinearConstant *
            (((favorableWindowCutoffBound q (3 * w) : ℕ) : ℝ) + 1) := ht
        _ ≤ cutoffTailLinearConstant *
            (A * ((w + 1 : ℕ) : ℝ) ^ 40) :=
          mul_le_mul_of_nonneg_left hcast cutoffTailLinearConstant_nonneg
        _ = _ := by ring
    have hc' : cutoffConjugateCap T
          (favorableWindowCutoffBound q (3 * w)) ≤
        cutoffConjugateLinearConstant T * A *
          ((w + 1 : ℕ) : ℝ) ^ 40 := by
      calc
        _ ≤ cutoffConjugateLinearConstant T *
            (((favorableWindowCutoffBound q (3 * w) : ℕ) : ℝ) + 1) := hc
        _ ≤ cutoffConjugateLinearConstant T *
            (A * ((w + 1 : ℕ) : ℝ) ^ 40) :=
          mul_le_mul_of_nonneg_left hcast
            (cutoffConjugateLinearConstant_nonneg T)
        _ = _ := by ring
    have ht0 := cutoffTailCap_nonneg (favorableWindowCutoffBound q (3 * w))
    have hc0 := cutoffConjugateCap_nonneg T
      (favorableWindowCutoffBound q (3 * w))
    have hAt : 0 ≤ cutoffTailLinearConstant * A *
        ((w + 1 : ℕ) : ℝ) ^ 40 := ht0.trans ht'
    have hAc : 0 ≤ cutoffConjugateLinearConstant T * A *
        ((w + 1 : ℕ) : ℝ) ^ 40 := hc0.trans hc'
    calc
      r ^ w * (2 * cutoffTailCap (favorableWindowCutoffBound q (3 * w))) *
          (2 * cutoffConjugateCap T
            (favorableWindowCutoffBound q (3 * w))) ≤
        r ^ w * (2 * (cutoffTailLinearConstant * A *
          ((w + 1 : ℕ) : ℝ) ^ 40)) *
          (2 * (cutoffConjugateLinearConstant T * A *
            ((w + 1 : ℕ) : ℝ) ^ 40)) := by gcongr
      _ = C * ((w + 1 : ℕ) : ℝ) ^ 80 * r ^ (w + 1) := by
        dsimp [C]
        rw [pow_succ]
        field_simp [hrpos.ne']; ring
  · exact hg

/-- Density estimates for the radius-`3w` symmetric window. -/
theorem eventually_tripleRadius_polynomialDensity
    (c : ℝ) (hc : 1 < c) (q : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      let a := 3 * w
      let W := a + 1 + a
      (5184 : ℝ) * q ^ 2 *
          (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < (w : ℝ) ^ 8 ∧
        (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < (W : ℝ) ^ 5 := by
  have hinvpos : 0 < c⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hc)
  have hden : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  let A : ℝ := (5184 : ℝ) * q ^ 2 * (c⁻¹ * (1 - c⁻¹)⁻¹)
  let B : ℝ := (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp4 : Tendsto (fun w : ℕ => (w : ℝ) ^ 4) atTop atTop :=
    (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp5 : Tendsto (fun w : ℕ => (w : ℝ) ^ 5) atTop atTop :=
    (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    hp4.eventually_gt_atTop (7 ^ 4 * A),
    hp5.eventually_gt_atTop B] with w hw h4 h5
  have hW : 3 * w + 1 + 3 * w ≤ 7 * w := by omega
  have hw4 : 0 < (w : ℝ) ^ 4 := by positivity
  dsimp only
  constructor
  · have hstrict := mul_lt_mul_of_pos_right h4 hw4
    calc
      A * (((3 * w + 1 + 3 * w : ℕ) : ℝ) ^ 4) ≤
          A * ((7 * (w : ℝ)) ^ 4) := by
            gcongr
            exact_mod_cast hW
      _ = (7 ^ 4 * A) * (w : ℝ) ^ 4 := by ring
      _ < (w : ℝ) ^ 4 * (w : ℝ) ^ 4 := hstrict
      _ = (w : ℝ) ^ 8 := by ring
  · calc
      B < (w : ℝ) ^ 5 := h5
      _ ≤ (((3 * w + 1 + 3 * w : ℕ) : ℝ) ^ 5) := by
        gcongr
        omega

end Research

/-!
# Exact doubles no longer obstruct eventual prefix-gcd growth
-/

namespace Research

open Filter Topology Real goldenRatio


/-- Once singleton/double-pair blocks are allowed, the old `large gcd or exact
double` dichotomy sharpens to unconditional eventual large gcd. -/
theorem eventually_two_eighthRoot_le_prefixGcd_of_pair
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    ∀ᶠ K : ℕ in atTop,
      2 * targetEighthRoot n K ≤
        (4 * n K).gcd (sharpPrefixPeriod n K) := by
  let ε : ℝ := (((qden : ℕ) : ℝ)⁻¹) ^ 2
  let η : ℝ := 1 - φ⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hη : 0 < η := by
    dsimp [η]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  have hevent : ∀ᶠ w : ℕ in atTop,
      2 ≤ w ∧
      (let a := 3 * w
       let W := a + 1 + a
       (5184 : ℝ) * q ^ 2 *
            (c⁻¹ * (1 - c⁻¹)⁻¹) * W ^ 4 < (w : ℝ) ^ 8 ∧
         (5184 : ℝ) * q ^ 2 * (1 - c⁻¹)⁻¹ < (W : ℝ) ^ 5) ∧
      ((φ⁻¹) ^ w *
          (2 * cutoffTailCap
            (favorableWindowCutoffBound q (3 * w))) < η ∧
       (φ⁻¹) ^ w *
          (2 * cutoffTailCap
            (favorableWindowCutoffBound q (3 * w))) *
          (2 * cutoffConjugateCap Tconj
            (favorableWindowCutoffBound q (3 * w))) < ε) := by
    exact (eventually_ge_atTop 2).and
      ((eventually_tripleRadius_polynomialDensity c hc q).and
        (((tendsto_tripleRadius_tailCap q).eventually
          (gt_mem_nhds hη)).and
         ((tendsto_tripleRadius_normProduct q Tconj).eventually
          (gt_mem_nhds hε))))
  have hroot := tendsto_targetEighthRoot_atTop n hmono
  filter_upwards [hroot.eventually hevent] with K hK
  let w := targetEighthRoot n K
  change 2 * w ≤ (4 * n K).gcd (sharpPrefixPeriod n K)
  by_contra hgnot
  have hgsmall : (4 * n K).gcd (sharpPrefixPeriod n K) < 2 * w := by omega
  have hw : 2 ≤ w := hK.1
  have hdensity := hK.2.1
  have hnorm := hK.2.2
  have hlow : w ^ 8 ≤ n K := targetEighthRoot_pow_le n K
  have hupp : n K ≤ (w + 1) ^ 8 :=
    (target_lt_eighthRoot_add_one_pow n K).le
  have h6cube : 6 ≤ w ^ 3 := by
    calc
      6 ≤ 2 ^ 3 := by norm_num
      _ ≤ w ^ 3 := Nat.pow_le_pow_left hw 3
  have h6four : 6 * w ≤ w ^ 4 := by
    calc
      6 * w ≤ w ^ 3 * w := Nat.mul_le_mul_right w h6cube
      _ = w ^ 4 := by ring
  have hfourEight : w ^ 4 < w ^ 8 :=
    Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hsmall : 6 * w < n K :=
    (h6four.trans_lt hfourEight).trans_le hlow
  have hgltN : (4 * n K).gcd (sharpPrefixPeriod n K) < n K :=
    hgsmall.trans (by omega)
  obtain ⟨X, r, v, hPX, hXbound, hX, hv, _hrpos, hrlt, hrne,
      hdistle⟩ :=
    exists_nonexact_nearHalf_evenQuotient_multiplier
      (sharpPrefixPeriod n K) (n K) (hpos K) hgltN
  apply favorable_nonexact_doublePair_pair_contradiction
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hqpos hq K w X r v (by omega) hsmall hPX hXbound hX hv
      hrlt hrne (hdistle.trans_lt hgsmall)
  · dsimp only
    exact hdensity.1.trans_le (by exact_mod_cast hlow)
  · exact hdensity.2
  · let a := 3 * w
    let W := a + 1 + a
    let P := sharpPrefixPeriod n K
    let Bval := n K * W ^ 8
    let Qpos := 8 * q * W
    dsimp only
    intro X' G hX' hG hdG
    let H := adaptiveLogCutoffPosition n K G Bval a a X' q
    have hHupper : H ≤ favorableCutoffUpper n K a q := by
      exact adaptiveLogCutoffPosition_le_favorableCutoffUpper
        n hpos K a q X' G (by dsimp [a]; omega)
          (by simpa [P] using hX')
          (by simpa [Qpos, W] using hG)
          (by simpa [Qpos, W] using hdG)
    have huppA : n K ≤ (a + 1) ^ 8 := by
      have hwa : w + 1 ≤ a + 1 := by dsimp [a]; omega
      exact hupp.trans (Nat.pow_le_pow_left hwa 8)
    have hUpperWindow : favorableCutoffUpper n K a q ≤
        favorableWindowCutoffBound q a :=
      favorableCutoffUpper_le_windowCutoffBound
        n hpos hmono K a q huppA
    let HB := favorableWindowCutoffBound q (3 * w)
    have hHH : H ≤ HB := by
      simpa [HB, a] using hHupper.trans hUpperWindow
    have ht : cutoffTailCap H ≤ cutoffTailCap HB :=
      cutoffTailCap_mono hHH
    have hcj : cutoffConjugateCap Tconj H ≤
        cutoffConjugateCap Tconj HB :=
      cutoffConjugateCap_mono Tconj hHH
    have ht2 : 2 * cutoffTailCap H ≤ 2 * cutoffTailCap HB :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    have hc2 : 2 * cutoffConjugateCap Tconj H ≤
        2 * cutoffConjugateCap Tconj HB :=
      mul_le_mul_of_nonneg_left hcj (by norm_num)
    have hpow : 0 ≤ (φ⁻¹ : ℝ) ^ w := by positivity
    have htailH :
        (φ⁻¹) ^ w * (2 * cutoffTailCap H) ≤
          (φ⁻¹) ^ w * (2 * cutoffTailCap HB) :=
      mul_le_mul_of_nonneg_left ht2 hpow
    constructor
    · exact htailH.trans_lt (by simpa [η, HB] using hnorm.1)
    · have hconjH : 0 ≤ 2 * cutoffConjugateCap Tconj H := by
        exact mul_nonneg (by norm_num) (cutoffConjugateCap_nonneg Tconj H)
      have htailHB : 0 ≤
          (φ⁻¹) ^ w * (2 * cutoffTailCap HB) := by
        exact mul_nonneg hpow
          (mul_nonneg (by norm_num) (cutoffTailCap_nonneg HB))
      calc
        (φ⁻¹) ^ w * (2 * cutoffTailCap H) *
            (2 * cutoffConjugateCap Tconj H) ≤
          (φ⁻¹) ^ w * (2 * cutoffTailCap HB) *
            (2 * cutoffConjugateCap Tconj H) :=
              mul_le_mul_of_nonneg_right htailH hconjH
        _ ≤ (φ⁻¹) ^ w * (2 * cutoffTailCap HB) *
            (2 * cutoffConjugateCap Tconj HB) :=
              mul_le_mul_of_nonneg_left hc2 htailHB
        _ < ε := by simpa [HB] using hnorm.2

end Research

/-!
# Exact count of soluble offsets for one progression modulus
-/

namespace Research

/-- In a consecutive window of length `W`, one fixed divisibility class modulo
`g>0` occurs at most `W/g+1` times. -/
theorem card_range_filter_dvd_add_le
    (g A W : ℕ) (hg : 0 < g) :
    ((Finset.range W).filter fun s => g ∣ A + s).card ≤ W / g + 1 := by
  classical
  let S := (Finset.range W).filter fun s => g ∣ A + s
  let f : ℕ → ℕ := fun s => s / g
  have hmap : Set.MapsTo f (S : Set ℕ) (Finset.range (W / g + 1) : Set ℕ) := by
    intro s hs
    have hsW : s < W := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    apply Finset.mem_range.mpr
    change s / g < W / g + 1
    have hdiv : s / g ≤ W / g :=
      Nat.div_le_div_right (Nat.le_of_lt hsW)
    exact Nat.lt_succ_of_le hdiv
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro s hs t ht heq
    have hsD : g ∣ A + s := (Finset.mem_filter.mp hs).2
    have htD : g ∣ A + t := (Finset.mem_filter.mp ht).2
    rcases le_total s t with hst | hts
    · have hdiffD : g ∣ t - s := by
        have hsub : (A + t) - (A + s) = t - s := by omega
        rw [← hsub]
        exact Nat.dvd_sub htD hsD
      have hsmod : s % g < g := Nat.mod_lt s hg
      have htmod : t % g < g := Nat.mod_lt t hg
      have hsdecomp := Nat.mod_add_div s g
      have htdecomp := Nat.mod_add_div t g
      have hdiffLt : t - s < g := by
        dsimp [f] at heq
        rw [heq] at hsdecomp
        omega
      have hzero := Nat.eq_zero_of_dvd_of_lt hdiffD hdiffLt
      omega
    · have hdiffD : g ∣ s - t := by
        have hsub : (A + s) - (A + t) = s - t := by omega
        rw [← hsub]
        exact Nat.dvd_sub hsD htD
      have hsmod : s % g < g := Nat.mod_lt s hg
      have htmod : t % g < g := Nat.mod_lt t hg
      have hsdecomp := Nat.mod_add_div s g
      have htdecomp := Nat.mod_add_div t g
      have hdiffLt : s - t < g := by
        dsimp [f] at heq
        rw [heq] at hsdecomp
        omega
      have hzero := Nat.eq_zero_of_dvd_of_lt hdiffD hdiffLt
      omega
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  simpa [S] using hc

/-- The same count after translating the window by an arbitrary base. -/
theorem card_range_filter_gcd_compatible_le
    (m p A W : ℕ) (hm : 0 < m) :
    ((Finset.range W).filter fun s => m.gcd p ∣ A + s).card ≤
      W / m.gcd p + 1 := by
  exact card_range_filter_dvd_add_le (m.gcd p) A W
    (Nat.gcd_pos_of_pos_left p hm)

/-- If the compatible gcd exceeds the window length, at most one offset is
soluble. -/
theorem card_range_filter_dvd_add_le_one
    (g A W : ℕ) (hgW : W < g) :
    ((Finset.range W).filter fun s => g ∣ A + s).card ≤ 1 := by
  have hg : 0 < g := by omega
  have hc := card_range_filter_dvd_add_le g A W hg
  rw [Nat.div_eq_of_lt hgW] at hc
  simpa using hc

end Research

/-!
# Weighted budget for one component after exact compatibility counting
-/

namespace Research

open scoped BigOperators

/-- The union-bound contribution of one component and one window side is its
fixed reduced-modulus cost times the number of compatible offsets. -/
theorem compatibleOffset_budget_le
    (m p A W R : ℕ) (hm : 0 < m) :
    let g := m.gcd p
    (∑ _s ∈ (Finset.range W).filter fun s => g ∣ A + s,
      (R / (m / g) + 1)) ≤
      (W / g + 1) * (R / (m / g) + 1) := by
  let g := m.gcd p
  have hg : 0 < g := Nat.gcd_pos_of_pos_left p hm
  have hc := card_range_filter_dvd_add_le g A W hg
  calc
    (∑ _s ∈ (Finset.range W).filter fun s => g ∣ A + s,
      (R / (m / g) + 1)) =
        ((Finset.range W).filter fun s => g ∣ A + s).card *
          (R / (m / g) + 1) := by simp
    _ ≤ (W / g + 1) * (R / (m / g) + 1) :=
      Nat.mul_le_mul_right _ hc

/-- For a low compatible gcd `g≤W`, the real-valued one-side budget is at most
`2RW/m + 2W/g`; the gcd cancels from the main density term. -/
theorem compatibleOffset_budget_cast_le
    (m p A W R : ℕ) (hm : 0 < m)
    (hgW : m.gcd p ≤ W) :
    ((∑ _s ∈ (Finset.range W).filter fun s => m.gcd p ∣ A + s,
      (R / (m / m.gcd p) + 1) : ℕ) : ℝ) ≤
      2 * (R : ℝ) * W / m + 2 * (W : ℝ) / m.gcd p := by
  let g := m.gcd p
  let q := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left p hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m p
  have hq : 0 < q := Nat.div_pos (Nat.gcd_le_left p hm) hg
  have hsumNat := compatibleOffset_budget_le m p A W R hm
  have hsumCast :
      ((∑ s ∈ (Finset.range W).filter fun s => g ∣ A + s,
        (R / q + 1) : ℕ) : ℝ) ≤
      ((W / g + 1) * (R / q + 1) : ℕ) := by
    exact_mod_cast hsumNat
  have hcountCast : ((W / g + 1 : ℕ) : ℝ) ≤
      (W : ℝ) / g + 1 := by
    push_cast
    gcongr
    exact Nat.cast_div_le
  have htermCast : ((R / q + 1 : ℕ) : ℝ) ≤
      (R : ℝ) * g / m + 1 := by
    push_cast
    have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / q := Nat.cast_div_le
    have hqcast : (q : ℝ) = (m : ℝ) / g := by
      dsimp [q, g]
      rw [Nat.cast_div hgm]
      exact_mod_cast (Nat.ne_of_gt hg)
    rw [hqcast] at hdiv
    have hmg : (0 : ℝ) < g := by exact_mod_cast hg
    have hmm : (0 : ℝ) < m := by exact_mod_cast hm
    calc
      ((R / q : ℕ) : ℝ) + 1 ≤ (R : ℝ) / ((m : ℝ) / g) + 1 := by
        linarith
      _ = (R : ℝ) * g / m + 1 := by field_simp
  have hWg : (1 : ℝ) ≤ (W : ℝ) / g := by
    have hgWreal : (g : ℝ) ≤ W := by exact_mod_cast hgW
    have hgreal : (0 : ℝ) < g := by exact_mod_cast hg
    exact (le_div_iff₀ hgreal).mpr (by simpa using hgWreal)
  have hcountTwo : (W : ℝ) / g + 1 ≤ 2 * (W : ℝ) / g := by
    calc
      (W : ℝ) / g + 1 ≤ (W : ℝ) / g + (W : ℝ) / g := by
        simpa using add_le_add_left hWg ((W : ℝ) / g)
      _ = 2 * (W : ℝ) / g := by ring
  have htermNonneg : 0 ≤ (R : ℝ) * g / m + 1 := by positivity
  have hcountNonneg : 0 ≤ ((W / g + 1 : ℕ) : ℝ) := by positivity
  calc
    ((∑ _s ∈ (Finset.range W).filter fun s => m.gcd p ∣ A + s,
      (R / (m / m.gcd p) + 1) : ℕ) : ℝ) ≤
        ((W / g + 1) * (R / q + 1) : ℕ) := by
          simpa [g, q] using hsumCast
    _ = ((W / g + 1 : ℕ) : ℝ) * ((R / q + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((W / g + 1 : ℕ) : ℝ) *
        ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_left htermCast hcountNonneg
    _ ≤ ((W : ℝ) / g + 1) * ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_right hcountCast htermNonneg
    _ ≤ (2 * (W : ℝ) / g) * ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_right hcountTwo htermNonneg
    _ = 2 * (R : ℝ) * W / m + 2 * (W : ℝ) / g := by
      have hgreal : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
      have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      field_simp [hgreal, hmreal]

end Research

/-!
# Summing the gcd-cancelled budget over all low-gcd components
-/

namespace Research

open scoped BigOperators

/-- Soluble two-window conditions whose component gcd with the progression step
is no larger than the window width. -/
def lowGcdCompatibleTwoWindowConditions
    (n : ℕ → ℕ) (K H W A X p : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (compatibleTwoWindowConditions n K H W A X p).filter fun u =>
    (n u.1.1).gcd p ≤ W

/-- Reindex the low-gcd compatible budget by selected position, side, and the
exact finite set of soluble offsets. -/
theorem lowGcdCompatible_budget_eq_component_sums
    (n : ℕ → ℕ) (K H W A X p R : ℕ) :
    (∑ u ∈ lowGcdCompatibleTwoWindowConditions n K H W A X p,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) =
    ∑ j ∈ laterPositionRange K H,
      ((∑ _s ∈ (Finset.range W).filter fun s =>
          (n j).gcd p ∣ A + s,
          (R / (n j / (n j).gcd p) + 1)) +
       (∑ _s ∈ (Finset.range W).filter fun s =>
          (n j).gcd p ∣ A + X + s,
          (R / (n j / (n j).gcd p) + 1))) *
        (if (n j).gcd p ≤ W then 1 else 0) := by
  classical
  unfold lowGcdCompatibleTwoWindowConditions
  rw [Finset.sum_filter]
  unfold compatibleTwoWindowConditions
  rw [Finset.sum_filter]
  unfold twoWindowConditions
  let F : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    if (twoWindowModulus n u).gcd p ∣ twoWindowOffset A X u then
      if (n u.1.1).gcd p ≤ W then
        R / (twoWindowModulus n u / (twoWindowModulus n u).gcd p) + 1
      else 0
    else 0
  change (∑ u ∈ ((laterPositionRange K H).product
      (Finset.range W)).product Finset.univ, F u) = _
  calc
    (∑ u ∈ ((laterPositionRange K H).product
        (Finset.range W)).product Finset.univ, F u) =
      ∑ js ∈ (laterPositionRange K H).product (Finset.range W),
        ∑ b ∈ (Finset.univ : Finset Bool), F (js, b) :=
          Finset.sum_product _ _ F
    _ = ∑ j ∈ laterPositionRange K H,
        ∑ s ∈ Finset.range W,
          ∑ b ∈ (Finset.univ : Finset Bool), F ((j, s), b) :=
      Finset.sum_product _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hg : (n j).gcd p ≤ W
      · simp [F, hg, twoWindowModulus, twoWindowOffset,
          add_assoc, add_comm, add_left_comm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          simp
        · rw [← Finset.sum_filter]
          simp
      · simp [F, hg, twoWindowModulus]

/-- Summed over all later positions and both window sides, the low-gcd main
budget is linear in `W`: `4RW Σ 1/n_j`; only the finite endpoint cost
`4W·#positions` remains. -/
theorem lowGcdCompatible_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H W A X p R : ℕ) :
    ((∑ u ∈ lowGcdCompatibleTwoWindowConditions n K H W A X p,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card := by
  rw [lowGcdCompatible_budget_eq_component_sums]
  push_cast
  calc
    _ ≤ ∑ j ∈ laterPositionRange K H,
        (4 * (R : ℝ) * W / n j + 4 * W) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hgW : (n j).gcd p ≤ W
      · have hleft := compatibleOffset_budget_cast_le
          (n j) p A W R (hpos j) hgW
        have hright := compatibleOffset_budget_cast_le
          (n j) p (A + X) W R (hpos j) hgW
        have hgpos : 0 < (n j).gcd p :=
          Nat.gcd_pos_of_pos_left p (hpos j)
        have hWg : (W : ℝ) / (n j).gcd p ≤ W := by
          have hgOne : (1 : ℝ) ≤ (n j).gcd p := by exact_mod_cast hgpos
          have hWnonneg : (0 : ℝ) ≤ W := by positivity
          exact (div_le_iff₀ (by exact_mod_cast hgpos)).mpr <| by
            nlinarith
        push_cast at hleft hright
        simp only [hgW, if_true, mul_one]
        calc
          _ ≤ (2 * (R : ℝ) * W / n j +
              2 * (W : ℝ) / (n j).gcd p) +
            (2 * (R : ℝ) * W / n j +
              2 * (W : ℝ) / (n j).gcd p) :=
                add_le_add hleft hright
          _ = 4 * (R : ℝ) * W / n j +
              4 * (W : ℝ) / (n j).gcd p := by ring
          _ ≤ 4 * (R : ℝ) * W / n j + 4 * W := by
            have h4 : 4 * (W : ℝ) / (n j).gcd p ≤ 4 * W := by
              calc
                4 * (W : ℝ) / (n j).gcd p =
                    4 * ((W : ℝ) / (n j).gcd p) := by ring
                _ ≤ 4 * W := mul_le_mul_of_nonneg_left hWg (by norm_num)
            exact add_le_add_right h4 _
      · simp [hgW]
        have hnj : (0 : ℝ) < n j := by exact_mod_cast hpos j
        positivity
    _ = 4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
      ring_nf

end Research

/-!
# The sparse high-gcd remainder of the compatible two-window family
-/

namespace Research

/-- Soluble conditions whose component gcd with the progression step is larger
than the window width. -/
def highGcdCompatibleTwoWindowConditions
    (n : ℕ → ℕ) (K H W A X p : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (compatibleTwoWindowConditions n K H W A X p).filter fun u =>
    W < (n u.1.1).gcd p

/-- A high-gcd component contributes at most one soluble offset on each of the
two sides, hence at most two conditions total. -/
theorem card_highGcdCompatibleTwoWindowConditions_le
    (n : ℕ → ℕ) (K H W A X p : ℕ) :
    (highGcdCompatibleTwoWindowConditions n K H W A X p).card ≤
      2 * (laterPositionRange K H).card := by
  classical
  let S := highGcdCompatibleTwoWindowConditions n K H W A X p
  let T := (laterPositionRange K H).product (Finset.univ : Finset Bool)
  let f : ((ℕ × ℕ) × Bool) → ℕ × Bool := fun u => (u.1.1, u.2)
  have hmap : Set.MapsTo f (S : Set ((ℕ × ℕ) × Bool)) (T : Set (ℕ × Bool)) := by
    intro u hu
    have huComp : u ∈ compatibleTwoWindowConditions n K H W A X p :=
      (Finset.mem_filter.mp hu).1
    have huTwo : u ∈ twoWindowConditions K H W :=
      (Finset.mem_filter.mp huComp).1
    have hj : u.1.1 ∈ laterPositionRange K H := by
      simpa [twoWindowConditions] using
        (Finset.mem_product.mp (Finset.mem_product.mp huTwo).1).1
    exact Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
  have hinj : Set.InjOn f (S : Set ((ℕ × ℕ) × Bool)) := by
    intro u hu v hv huv
    have huComp := (Finset.mem_filter.mp hu).1
    have hvComp := (Finset.mem_filter.mp hv).1
    have huHigh := (Finset.mem_filter.mp hu).2
    have hvHigh := (Finset.mem_filter.mp hv).2
    have huTwo := (Finset.mem_filter.mp huComp).1
    have hvTwo := (Finset.mem_filter.mp hvComp).1
    have huCompat := (Finset.mem_filter.mp huComp).2
    have hvCompat := (Finset.mem_filter.mp hvComp).2
    dsimp [f] at huv
    have hju : u.1.1 = v.1.1 :=
      congrArg (fun z : ℕ × Bool => z.1) huv
    have hbu : u.2 = v.2 :=
      congrArg (fun z : ℕ × Bool => z.2) huv
    have hsu : u.1.2 < W := by
      have hs := (Finset.mem_product.mp (Finset.mem_product.mp huTwo).1).2
      exact Finset.mem_range.mp hs
    have hsv : v.1.2 < W := by
      have hs := (Finset.mem_product.mp (Finset.mem_product.mp hvTwo).1).2
      exact Finset.mem_range.mp hs
    let g := (n u.1.1).gcd p
    have hgW : W < g := by simpa [g] using huHigh
    have hg : 0 < g := by omega
    have huD : g ∣ A + u.1.2 + (if u.2 = true then X else 0) := by
      simpa [g, twoWindowModulus, twoWindowOffset] using huCompat
    have hvD : g ∣ A + v.1.2 + (if u.2 = true then X else 0) := by
      simpa [g, twoWindowModulus, twoWindowOffset, hju, hbu] using hvCompat
    have hsEq : u.1.2 = v.1.2 := by
      rcases le_total u.1.2 v.1.2 with hle | hle
      · have hd : g ∣ v.1.2 - u.1.2 := by
          have hsub :
              (A + v.1.2 + (if u.2 = true then X else 0)) -
                (A + u.1.2 + (if u.2 = true then X else 0)) =
                  v.1.2 - u.1.2 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hvD huD
        have hlt : v.1.2 - u.1.2 < g := by omega
        have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
        omega
      · have hd : g ∣ u.1.2 - v.1.2 := by
          have hsub :
              (A + u.1.2 + (if u.2 = true then X else 0)) -
                (A + v.1.2 + (if u.2 = true then X else 0)) =
                  u.1.2 - v.1.2 := by omega
          rw [← hsub]
          exact Nat.dvd_sub huD hvD
        have hlt : u.1.2 - v.1.2 < g := by omega
        have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
        omega
    rcases u with ⟨⟨uj, us⟩, ub⟩
    rcases v with ⟨⟨vj, vs⟩, vb⟩
    simp only at hju hbu hsEq
    subst vj
    subst vs
    subst vb
    rfl
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  have hT : T.card = 2 * (laterPositionRange K H).card := by
    simp [T, Nat.mul_comm]
  simpa [S, hT] using hc

/-- Low and high gcd conditions partition the complete compatible family. -/
theorem lowGcd_union_highGcd_eq_compatible
    (n : ℕ → ℕ) (K H W A X p : ℕ) :
    lowGcdCompatibleTwoWindowConditions n K H W A X p ∪
      highGcdCompatibleTwoWindowConditions n K H W A X p =
    compatibleTwoWindowConditions n K H W A X p := by
  classical
  ext u
  by_cases hu : u ∈ compatibleTwoWindowConditions n K H W A X p
  · simp [lowGcdCompatibleTwoWindowConditions,
      highGcdCompatibleTwoWindowConditions, hu]
    omega
  · simp [lowGcdCompatibleTwoWindowConditions,
      highGcdCompatibleTwoWindowConditions, hu]

/-- The two parts of the gcd partition are disjoint. -/
theorem disjoint_lowGcd_highGcd
    (n : ℕ → ℕ) (K H W A X p : ℕ) :
    Disjoint
      (lowGcdCompatibleTwoWindowConditions n K H W A X p)
      (highGcdCompatibleTwoWindowConditions n K H W A X p) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hlu hhu
  have hl := (Finset.mem_filter.mp hlu).2
  have hh := (Finset.mem_filter.mp hhu).2
  omega

end Research

/-!
# Linear compatible budget whenever the gcd is at most four window widths
-/

namespace Research

open scoped BigOperators

/-- The per-side gcd-cancellation estimate remains linear in `W` under the
weaker geometric bound `gcd(m,p)≤4W`. -/
theorem compatibleOffset_budget_cast_le_fourWidth
    (m p A W R : ℕ) (hm : 0 < m)
    (hgW : m.gcd p ≤ 4 * W) :
    ((∑ _s ∈ (Finset.range W).filter fun s => m.gcd p ∣ A + s,
      (R / (m / m.gcd p) + 1) : ℕ) : ℝ) ≤
      5 * (R : ℝ) * W / m + 5 * (W : ℝ) / m.gcd p := by
  let g := m.gcd p
  let q := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left p hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m p
  have hsumNat := compatibleOffset_budget_le m p A W R hm
  have hsumCast :
      ((∑ _s ∈ (Finset.range W).filter fun s => g ∣ A + s,
        (R / q + 1) : ℕ) : ℝ) ≤
      ((W / g + 1) * (R / q + 1) : ℕ) := by
    exact_mod_cast hsumNat
  have hcountCast : ((W / g + 1 : ℕ) : ℝ) ≤
      (W : ℝ) / g + 1 := by
    push_cast
    gcongr
    exact Nat.cast_div_le
  have htermCast : ((R / q + 1 : ℕ) : ℝ) ≤
      (R : ℝ) * g / m + 1 := by
    push_cast
    have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / q := Nat.cast_div_le
    have hqcast : (q : ℝ) = (m : ℝ) / g := by
      dsimp [q, g]
      rw [Nat.cast_div hgm]
      exact_mod_cast (Nat.ne_of_gt hg)
    rw [hqcast] at hdiv
    calc
      ((R / q : ℕ) : ℝ) + 1 ≤ (R : ℝ) / ((m : ℝ) / g) + 1 := by
        linarith
      _ = (R : ℝ) * g / m + 1 := by field_simp
  have hOne : (1 : ℝ) ≤ 4 * (W : ℝ) / g := by
    have hcast : (g : ℝ) ≤ 4 * W := by exact_mod_cast hgW
    have hgr : (0 : ℝ) < g := by exact_mod_cast hg
    exact (le_div_iff₀ hgr).mpr (by simpa [mul_comm] using hcast)
  have hcountFive : (W : ℝ) / g + 1 ≤ 5 * (W : ℝ) / g := by
    calc
      (W : ℝ) / g + 1 ≤ (W : ℝ) / g + 4 * (W : ℝ) / g :=
        add_le_add_right hOne _
      _ = 5 * (W : ℝ) / g := by ring
  have htermNonneg : 0 ≤ (R : ℝ) * g / m + 1 := by positivity
  have hcountNonneg : 0 ≤ ((W / g + 1 : ℕ) : ℝ) := by positivity
  calc
    ((∑ _s ∈ (Finset.range W).filter fun s => m.gcd p ∣ A + s,
      (R / (m / m.gcd p) + 1) : ℕ) : ℝ) ≤
        ((W / g + 1) * (R / q + 1) : ℕ) := by
          simpa [g, q] using hsumCast
    _ = ((W / g + 1 : ℕ) : ℝ) * ((R / q + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((W / g + 1 : ℕ) : ℝ) *
        ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_left htermCast hcountNonneg
    _ ≤ ((W : ℝ) / g + 1) * ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_right hcountCast htermNonneg
    _ ≤ (5 * (W : ℝ) / g) * ((R : ℝ) * g / m + 1) :=
      mul_le_mul_of_nonneg_right hcountFive htermNonneg
    _ = 5 * (R : ℝ) * W / m + 5 * (W : ℝ) / g := by
      have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
      have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      field_simp [hgr, hmr]

/-- All compatible conditions satisfying the geometric four-width gcd bound. -/
def fourWidthGcdCompatibleTwoWindowConditions
    (n : ℕ → ℕ) (K H W A X p : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (compatibleTwoWindowConditions n K H W A X p).filter fun u =>
    (n u.1.1).gcd p ≤ 4 * W

/-- Exact reindexing of the four-width family by component and side. -/
theorem fourWidthGcdCompatible_budget_eq_component_sums
    (n : ℕ → ℕ) (K H W A X p R : ℕ) :
    (∑ u ∈ fourWidthGcdCompatibleTwoWindowConditions n K H W A X p,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) =
    ∑ j ∈ laterPositionRange K H,
      ((∑ _s ∈ (Finset.range W).filter fun s =>
          (n j).gcd p ∣ A + s,
          (R / (n j / (n j).gcd p) + 1)) +
       (∑ _s ∈ (Finset.range W).filter fun s =>
          (n j).gcd p ∣ A + X + s,
          (R / (n j / (n j).gcd p) + 1))) *
        (if (n j).gcd p ≤ 4 * W then 1 else 0) := by
  classical
  unfold fourWidthGcdCompatibleTwoWindowConditions
  rw [Finset.sum_filter]
  unfold compatibleTwoWindowConditions
  rw [Finset.sum_filter]
  unfold twoWindowConditions
  let F : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    if (twoWindowModulus n u).gcd p ∣ twoWindowOffset A X u then
      if (n u.1.1).gcd p ≤ 4 * W then
        R / (twoWindowModulus n u / (twoWindowModulus n u).gcd p) + 1
      else 0
    else 0
  change (∑ u ∈ ((laterPositionRange K H).product
      (Finset.range W)).product Finset.univ, F u) = _
  calc
    (∑ u ∈ ((laterPositionRange K H).product
        (Finset.range W)).product Finset.univ, F u) =
      ∑ js ∈ (laterPositionRange K H).product (Finset.range W),
        ∑ b ∈ (Finset.univ : Finset Bool), F (js, b) :=
          Finset.sum_product _ _ F
    _ = ∑ j ∈ laterPositionRange K H,
        ∑ s ∈ Finset.range W,
          ∑ b ∈ (Finset.univ : Finset Bool), F ((j, s), b) :=
      Finset.sum_product _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hg : (n j).gcd p ≤ 4 * W
      · simp [F, hg, twoWindowModulus, twoWindowOffset,
          add_assoc, add_comm, add_left_comm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          simp
        · rw [← Finset.sum_filter]
          simp
      · simp [F, hg, twoWindowModulus]

/-- The complete four-width family over both sides has a main term linear in
`W`, plus only a finite endpoint cost. -/
theorem fourWidthGcdCompatible_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H W A X p R : ℕ) :
    ((∑ u ∈ fourWidthGcdCompatibleTwoWindowConditions n K H W A X p,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      10 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        10 * W * (laterPositionRange K H).card := by
  rw [fourWidthGcdCompatible_budget_eq_component_sums]
  push_cast
  calc
    _ ≤ ∑ j ∈ laterPositionRange K H,
        (10 * (R : ℝ) * W / n j + 10 * W) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hgW : (n j).gcd p ≤ 4 * W
      · have hleft := compatibleOffset_budget_cast_le_fourWidth
          (n j) p A W R (hpos j) hgW
        have hright := compatibleOffset_budget_cast_le_fourWidth
          (n j) p (A + X) W R (hpos j) hgW
        have hgpos : 0 < (n j).gcd p :=
          Nat.gcd_pos_of_pos_left p (hpos j)
        have hWg : (W : ℝ) / (n j).gcd p ≤ W := by
          have hgOne : (1 : ℝ) ≤ (n j).gcd p := by exact_mod_cast hgpos
          exact (div_le_iff₀ (by exact_mod_cast hgpos)).mpr <| by
            have hWnonneg : (0 : ℝ) ≤ W := by positivity
            nlinarith
        push_cast at hleft hright
        simp only [hgW, if_true, mul_one]
        calc
          _ ≤ (5 * (R : ℝ) * W / n j +
              5 * (W : ℝ) / (n j).gcd p) +
            (5 * (R : ℝ) * W / n j +
              5 * (W : ℝ) / (n j).gcd p) :=
                add_le_add hleft hright
          _ = 10 * (R : ℝ) * W / n j +
              10 * (W : ℝ) / (n j).gcd p := by ring
          _ ≤ 10 * (R : ℝ) * W / n j + 10 * W := by
            have h10 : 10 * (W : ℝ) / (n j).gcd p ≤ 10 * W := by
              calc
                10 * (W : ℝ) / (n j).gcd p =
                    10 * ((W : ℝ) / (n j).gcd p) := by ring
                _ ≤ 10 * W := mul_le_mul_of_nonneg_left hWg (by norm_num)
            exact add_le_add_right h10 _
      · simp [hgW]
        have hnj : (0 : ℝ) < n j := by exact_mod_cast hpos j
        positivity
    _ = 10 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        10 * W * (laterPositionRange K H).card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
      ring_nf

end Research

/-!
# Linear-width near-half off-center budget
-/

namespace Research

open scoped BigOperators

/-- The geometric core of the near-half construction: deleting the two aligned
centers forces every remaining soluble gcd below four window widths. -/
theorem nearHalf_offCenter_gcd_le_fourWidth
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H L J X r v : ℕ) (hL : L < n K)
    (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    ∀ u ∈ nearHalfOffCenterConditions n K H W A X p L sR,
      (twoWindowModulus n u).gcd p ≤ 4 * W := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let C := nearHalfCenterConditions n K H W A X p L sR
  let I := compatibleTwoWindowConditions n K H W A X p
  let O := nearHalfOffCenterConditions n K H W A X p L sR
  have hcenterRight : A + sR + X = 2 * n K * (v + 1) := by
    have hsrr : sR + r = n K + L := by dsimp [sR]; omega
    rw [hX]
    calc
      A + sR + (r + 2 * n K * v) =
          2 * n K + 2 * n K * v := by
        dsimp [A]
        omega
      _ = 2 * n K * (v + 1) := by ring
  have hspecialRight : 4 * n K ∣ 2 * (A + sR + X) := by
    rw [hcenterRight]
    exact ⟨v + 1, by ring⟩
  dsimp only
  intro u huO
  have huData := Finset.mem_sdiff.mp huO
  have huI := huData.1
  have huNotC := huData.2
  have huBase := (Finset.mem_filter.mp huI).1
  have huComp := (Finset.mem_filter.mp huI).2
  have huInner := (Finset.mem_product.mp huBase).1
  have huPair := Finset.mem_product.mp huInner
  have hsW := Finset.mem_range.mp huPair.2
  by_cases hside : u.2 = false
  · have hcomp : (n u.1.1).gcd (4 * n K) ∣ n K - L + u.1.2 := by
      simpa [twoWindowModulus, twoWindowOffset, p, A, hside] using huComp
    have hne : u.1.2 ≠ L := by
      intro heq
      apply huNotC
      apply Finset.mem_filter.mpr
      exact ⟨huI, Or.inl ⟨hside, heq⟩⟩
    have hbound := (left_window_compatible_gcd_le
      (n u.1.1) (n K) L u.1.2 (hpos u.1.1) hL.le hcomp).resolve_left hne
    have hdist : u.1.2.dist L ≤ W := by
      have hLW : L < W := by dsimp [W]; omega
      rcases le_total u.1.2 L with hle | hge
      · rw [Nat.dist_eq_sub_of_le hle]
        omega
      · rw [Nat.dist_eq_sub_of_le_right hge]
        omega
    dsimp [twoWindowModulus, p]
    exact hbound.trans (Nat.mul_le_mul_left 4 hdist)
  · have hsideTrue : u.2 = true := Bool.eq_true_of_not_eq_false hside
    have hcomp : (n u.1.1).gcd (4 * n K) ∣ A + u.1.2 + X := by
      simpa [twoWindowModulus, twoWindowOffset, p, hsideTrue] using huComp
    have hne : u.1.2 ≠ sR := by
      intro heq
      apply huNotC
      apply Finset.mem_filter.mpr
      exact ⟨huI, Or.inr ⟨hsideTrue, heq⟩⟩
    have hbound := (right_window_compatible_gcd_le
      (n u.1.1) (n K) A X u.1.2 sR (hpos u.1.1)
        hcomp hspecialRight).resolve_left hne
    have hdist : u.1.2.dist sR ≤ W := by
      rcases le_total u.1.2 sR with hle | hge
      · rw [Nat.dist_eq_sub_of_le hle]
        omega
      · rw [Nat.dist_eq_sub_of_le_right hge]
        omega
    dsimp [twoWindowModulus, p]
    exact hbound.trans <| calc
      2 * u.1.2.dist sR ≤ 2 * W := Nat.mul_le_mul_left 2 hdist
      _ ≤ 4 * W := by omega

/-- The outside-block off-center family is a subset of the geometric
four-width compatible family. -/
theorem nearHalfOutsideBlock_offCenter_subset_fourWidth
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H L J X r v : ℕ) (B : Finset ℕ) (hL : L < n K)
    (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    nearHalfOutsideBlockOffCenterConditions n K H W A X p L sR B ⊆
      fourWidthGcdCompatibleTwoWindowConditions n K H W A X p := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  dsimp only
  intro u hu
  have huData := Finset.mem_sdiff.mp hu
  have huOutsideCompat := huData.1
  have huNotOutsideCenter := huData.2
  have huBaseOutside := (Finset.mem_filter.mp huOutsideCompat).1
  have huNotB := (Finset.mem_filter.mp huBaseOutside).2
  have huCompat := (Finset.mem_filter.mp huOutsideCompat).2
  have huBase := (Finset.mem_filter.mp huBaseOutside).1
  have huOldCompat : u ∈ compatibleTwoWindowConditions n K H W A X p :=
    Finset.mem_filter.mpr ⟨huBase, huCompat⟩
  have huNotOldCenter :
      u ∉ nearHalfCenterConditions n K H W A X p L sR := by
    intro huCenter
    apply huNotOutsideCenter
    exact Finset.mem_filter.mpr ⟨huCenter, huNotB⟩
  have huOldOff : u ∈ nearHalfOffCenterConditions n K H W A X p L sR :=
    Finset.mem_sdiff.mpr ⟨huOldCompat, huNotOldCenter⟩
  apply Finset.mem_filter.mpr
  refine ⟨huOldCompat, ?_⟩
  exact nearHalf_offCenter_gcd_le_fourWidth n hpos K H L J X r v
    hL hX hrUpper hsRWindow u huOldOff

/-- Exact compatibility counting improves the filtered near-half off-center
budget from quadratic to linear dependence on the window width. -/
theorem nearHalfOutsideBlock_offCenter_linear_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H L J X r v R : ℕ) (B : Finset ℕ) (hL : L < n K)
    (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let O := nearHalfOutsideBlockOffCenterConditions
      n K H W A X p L sR B
    ((∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      10 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        10 * W * (laterPositionRange K H).card := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let O := nearHalfOutsideBlockOffCenterConditions
    n K H W A X p L sR B
  dsimp only
  have hsub : O ⊆
      fourWidthGcdCompatibleTwoWindowConditions n K H W A X p :=
    nearHalfOutsideBlock_offCenter_subset_fourWidth n hpos
      K H L J X r v B hL hX hrUpper hsRWindow
  have hnat :
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) ≤
      ∑ u ∈ fourWidthGcdCompatibleTwoWindowConditions n K H W A X p,
        (R / (twoWindowModulus n u /
          (twoWindowModulus n u).gcd p) + 1) :=
    Finset.sum_le_sum_of_subset hsub
  have hcast :
      (((∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) : ℕ) : ℝ) ≤
      ((∑ u ∈ fourWidthGcdCompatibleTwoWindowConditions n K H W A X p,
        (R / (twoWindowModulus n u /
          (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans
    (fourWidthGcdCompatible_budget_cast_le n hpos K H W A X p R)

end Research

/-!
# Linear budget when only an initial cluster of aligned centers is protected
-/

namespace Research

open scoped BigOperators

/-- A four-condition-per-position envelope containing both possible aligned
center conditions after the protected cutoff. -/
def lateAlignedCenterEnvelope (G H L sR : ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  (((Finset.Ico G H).product ({L, sR} : Finset ℕ)).product
    (Finset.univ : Finset Bool))

/-- Protecting aligned centers only before `G` leaves the true full off-center
family plus at most four fixed center labels per position in `[G,H)`. -/
theorem partialOutsideBlock_subset_fullOffCenter_union_lateEnvelope
    (n : ℕ → ℕ) (K G H W A X p L sR : ℕ) (Block : Finset ℕ) :
    let C0 := nearHalfOutsideBlockCenterConditions
      n K G W A X p L sR Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    let Oall := nearHalfOutsideBlockOffCenterConditions
      n K H W A X p L sR Block
    O ⊆ Oall ∪ lateAlignedCenterEnvelope G H L sR := by
  classical
  dsimp only
  intro u huO
  have huData := Finset.mem_sdiff.mp huO
  have huCompatH := huData.1
  have huNotC0 := huData.2
  by_cases huCH : u ∈ nearHalfOutsideBlockCenterConditions
      n K H W A X p L sR Block
  · apply Finset.mem_union.mpr
    right
    have huOldCenter := (Finset.mem_filter.mp huCH).1
    have huCenter := (Finset.mem_filter.mp huOldCenter).2
    have huCompat := (Finset.mem_filter.mp huOldCenter).1
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huOuter := Finset.mem_product.mp huBase
    have huInner := Finset.mem_product.mp huOuter.1
    have hjRange := Finset.mem_filter.mp huInner.1
    have hjH := Finset.mem_range.mp hjRange.1
    have hKj := hjRange.2
    have hsCenter : u.1.2 ∈ ({L, sR} : Finset ℕ) := by
      rcases huCenter with hleft | hright
      · simp [hleft.2]
      · simp [hright.2]
    have hGj : G ≤ u.1.1 := by
      by_contra hnot
      have hjG : u.1.1 < G := by omega
      apply huNotC0
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp huCH).2⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, huCenter⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp huCompat).2⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, huInner.2⟩, huOuter.2⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr hjG, hKj⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, hsCenter⟩, Finset.mem_univ _⟩
    exact Finset.mem_Ico.mpr ⟨hGj, hjH⟩
  · apply Finset.mem_union.mpr
    left
    exact Finset.mem_sdiff.mpr ⟨huCompatH, huCH⟩

/-- The late aligned-center envelope has only four labels per position, so its
reduced-modulus budget has no factor of the window width. -/
theorem lateAlignedCenterEnvelope_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (G H L sR p R : ℕ) (hp : 0 < p) :
    ((∑ u ∈ lateAlignedCenterEnvelope G H L sR,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      4 * ((R : ℝ) * p *
        (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) +
        (Finset.Ico G H).card) := by
  classical
  let cost : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1
  let upper : ℕ → ℕ := fun j => (R * p) / n j + 1
  have hpoint : ∀ u, cost u ≤ upper u.1.1 := by
    intro u
    dsimp [cost, upper]
    rw [div_div_gcd_eq_mul_div R (twoWindowModulus n u) p]
    · apply Nat.add_le_add_right
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_left R (Nat.gcd_le_right _ hp)
    · exact hpos u.1.1
  have hnat : (∑ u ∈ lateAlignedCenterEnvelope G H L sR, cost u) ≤
      4 * ∑ j ∈ Finset.Ico G H, upper j := by
    calc
      (∑ u ∈ lateAlignedCenterEnvelope G H L sR, cost u) ≤
          ∑ u ∈ lateAlignedCenterEnvelope G H L sR, upper u.1.1 := by
            apply Finset.sum_le_sum
            intro u hu
            exact hpoint u
      _ = ({L, sR} : Finset ℕ).card * 2 *
          ∑ j ∈ Finset.Ico G H, upper j := by
            simp [lateAlignedCenterEnvelope, Finset.sum_product]
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ j ∈ Finset.Ico G H, upper j := by
        have hc : ({L, sR} : Finset ℕ).card ≤ 2 := by
          simpa using Finset.card_insert_le L ({sR} : Finset ℕ)
        have hc2 : ({L, sR} : Finset ℕ).card * 2 ≤ 4 := by omega
        exact Nat.mul_le_mul_right _ hc2
  have hcast :
      (((∑ u ∈ lateAlignedCenterEnvelope G H L sR, cost u) : ℕ) : ℝ) ≤
        (4 * ∑ j ∈ Finset.Ico G H, upper j : ℕ) := by
    exact_mod_cast hnat
  have hsum := cast_sum_nat_div_add_one_le
    (Finset.Ico G H) n (fun j hj => hpos j) (R * p)
  dsimp [cost] at hcast
  calc
    ((∑ u ∈ lateAlignedCenterEnvelope G H L sR,
      (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
        ((4 * ∑ j ∈ Finset.Ico G H, upper j : ℕ) : ℝ) := hcast
    _ = 4 * (((∑ j ∈ Finset.Ico G H, upper j) : ℕ) : ℝ) := by
      push_cast
      ring
    _ ≤ 4 * (((R * p : ℕ) : ℝ) *
        (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) +
        (Finset.Ico G H).card) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [upper] using hsum
      · norm_num
    _ = 4 * ((R : ℝ) * p *
        (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) +
        (Finset.Ico G H).card) := by
      push_cast
      ring

/-- Hybrid bound: exact counting handles all true off-center conditions
linearly in `W`, while unprotected later aligned centers cost only four labels
per position. -/
theorem finsetBlock_partialCenter_linear_offBudget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G H L J X r v R : ℕ) (Block : Finset ℕ)
    (hL : L < n K) (hX : X = r + (2 * n K) * v)
    (hrUpper : r ≤ n K + L)
    (hsRWindow : n K + L - r < L + 1 + J) :
    let A := n K - L
    let W := L + 1 + J
    let p := 4 * n K
    let sR := n K + L - r
    let C0 := nearHalfOutsideBlockCenterConditions
      n K G W A X p L sR Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    ((∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      10 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        10 * W * (laterPositionRange K H).card +
        4 * ((R : ℝ) * p *
          (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) +
          (Finset.Ico G H).card) := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := 4 * n K
  let sR := n K + L - r
  let C0 := nearHalfOutsideBlockCenterConditions
    n K G W A X p L sR Block
  let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
  let Oall := nearHalfOutsideBlockOffCenterConditions
    n K H W A X p L sR Block
  let Late := lateAlignedCenterEnvelope G H L sR
  dsimp only
  have hsub : O ⊆ Oall ∪ Late :=
    partialOutsideBlock_subset_fullOffCenter_union_lateEnvelope
      n K G H W A X p L sR Block
  let cost : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1
  have hsplitNat : (∑ u ∈ O, cost u) ≤
      (∑ u ∈ Oall, cost u) + ∑ u ∈ Late, cost u := by
    calc
      (∑ u ∈ O, cost u) ≤ ∑ u ∈ Oall ∪ Late, cost u :=
        Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ u ∈ Oall, cost u) + ∑ u ∈ Late, cost u := by
        have hu := Finset.sum_union_inter (s₁ := Oall) (s₂ := Late)
          (f := cost)
        omega
  have hsplit : (((∑ u ∈ O, cost u) : ℕ) : ℝ) ≤
      (((∑ u ∈ Oall, cost u) : ℕ) : ℝ) +
        (((∑ u ∈ Late, cost u) : ℕ) : ℝ) := by
    exact_mod_cast hsplitNat
  have hoff := nearHalfOutsideBlock_offCenter_linear_budget_cast_le
    n hpos K H L J X r v R Block hL hX hrUpper hsRWindow
  have hlate := lateAlignedCenterEnvelope_budget_cast_le
    n hpos G H L sR p R (by
      dsimp [p]
      exact mul_pos (by norm_num) (hpos K))
  dsimp [cost] at hsplit
  exact hsplit.trans (add_le_add hoff hlate)

end Research
/-!
# Protected center density after a power-of-two rescaling of the progression
-/

namespace Research

/-- Pull back the standard globally safe residues under multiplication by a
power of two modulo the odd CRT period. -/
def powerTwoScaledGlobalCenterSafeResidues
    {k : ℕ} (p : Fin k → ℕ) (v e : ℕ) : Finset ℕ :=
  let M := ∏ i, p i
  (Finset.range M).filter fun t =>
    (2 ^ e * t) % M ∈ globalCenterSafeResidues p v

/-- Multiplication by `2^e` permutes the odd CRT residue ring, so pulling back
safe residues preserves their exact cardinality. -/
theorem card_powerTwoScaledGlobalCenterSafeResidues
    {k : ℕ} (p : Fin k → ℕ) (v e : ℕ) (hpOdd : ∀ i, Odd (p i))
    (hM : 0 < ∏ i, p i) :
    (powerTwoScaledGlobalCenterSafeResidues p v e).card =
      (globalCenterSafeResidues p v).card := by
  classical
  let M := ∏ i, p i
  let E := 2 ^ e
  let f : ℕ → ℕ := fun t => (E * t) % M
  have hEM : E.Coprime M := by
    apply Nat.Coprime.prod_right
    intro i hi
    exact (Nat.coprime_two_left.mpr (hpOdd i)).pow_left e
  have hmap : Set.MapsTo f (Finset.range M : Set ℕ)
      (Finset.range M : Set ℕ) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hinj : Set.InjOn f (Finset.range M : Set ℕ) := by
    intro a ha b hb hab
    have hmod : E * a ≡ E * b [MOD M] := hab
    have hcancel : a ≡ b [MOD M] :=
      Nat.ModEq.cancel_left_of_coprime hEM.symm.gcd_eq_one hmod
    exact hcancel.eq_of_lt_of_lt (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb)
  have hsurj : Set.SurjOn f (Finset.range M : Set ℕ)
      (Finset.range M : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le f hmap hinj (by simp)
  apply Finset.card_bij
      (fun t ht => f t)
  · intro t ht
    have htData := Finset.mem_filter.mp ht
    exact (Finset.mem_filter.mp ht).2
  · intro a ha b hb hab
    exact hinj (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hab
  · intro z hz
    have hzRange : z ∈ Finset.range M := by
      exact Finset.mem_range.mpr <| by
        have := (Finset.mem_filter.mp hz).1
        simpa [globalCenterSafeResidues, M] using this
    obtain ⟨t, htRange, hft⟩ := hsurj hzRange
    refine ⟨t, Finset.mem_filter.mpr ⟨htRange, ?_⟩, hft⟩
    have hft' : (2 ^ e * t) % (∏ i, p i) = z := by
      simpa [f, E, M] using hft
    rw [hft']
    exact hz

/-- Replicate the pulled-back safe residues through `T` complete CRT periods. -/
def replicatedPowerTwoScaledGlobalCenterSafeResidues
    {k : ℕ} (p : Fin k → ℕ) (v e T : ℕ) : Finset ℕ :=
  let M := ∏ i, p i
  ((Finset.range T).product
      (powerTwoScaledGlobalCenterSafeResidues p v e)).image fun z =>
    z.2 + M * z.1

/-- Exact cardinality of the replicated pulled-back safe family. -/
theorem card_replicatedPowerTwoScaledGlobalCenterSafeResidues
    {k : ℕ} (p : Fin k → ℕ) (v e T : ℕ) (hM : 0 < ∏ i, p i) :
    (replicatedPowerTwoScaledGlobalCenterSafeResidues p v e T).card =
      T * (powerTwoScaledGlobalCenterSafeResidues p v e).card := by
  classical
  unfold replicatedPowerTwoScaledGlobalCenterSafeResidues
  rw [Finset.card_image_of_injOn]
  · simp
  · intro z hz w hw hzw
    have hzlt : z.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hz).2).1
    have hwlt : w.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hw).2).1
    have hrem := congrArg (fun x => x % (∏ i, p i)) hzw
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt,
      Nat.mod_eq_of_lt hwlt] at hrem
    have hblock : z.1 = w.1 := by
      change z.2 + (∏ i, p i) * z.1 =
        w.2 + (∏ i, p i) * w.1 at hzw
      rw [hrem] at hzw
      exact Nat.mul_left_cancel hM (Nat.add_left_cancel hzw)
    cases z
    cases w
    simp_all

/-- The standard polynomial protected density survives replacing `t` by
`2^e t` in both center congruence forms. -/
theorem exists_exact_period_with_scaled_polynomially_many_powerTwo_centers
    {ι : Type*} [DecidableEq ι]
    (Q : Finset ℕ) (C : Finset ι) (side : ι → Bool)
    (a qmod : ι → ℕ) (step v e : ℕ)
    (hQ3 : ∀ q ∈ Q, 3 ≤ q)
    (hQodd : ∀ q ∈ Q, Odd q)
    (hcover : ∀ u ∈ C, ∃ q ∈ Q, ∀ t,
      qmod u ∣ a u + step * t →
        if side u then q ∣ v + 1 + 2 * (2 ^ e * t)
        else q ∣ 4 * (2 ^ e * t) + 1) :
    let S := centerPrimeFactors Q
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C a qmod step (T * M)).card := by
  classical
  let S := centerPrimeFactors Q
  have hSdata := centerPrimeFactors_prime_odd_ge_three Q hQ3 hQodd
  have hSprime : ∀ z ∈ S, z.Prime := fun z hz => (hSdata z hz).1
  have hSodd : ∀ z ∈ S, Odd z := fun z hz => (hSdata z hz).2.1
  obtain ⟨p, hprod, hpPrime, hp3, hpTwo, hpPair, hEnumCovers,
      hsafeBound⟩ :=
    exists_prime_enumeration_with_global_safe_bound_onto
      S v hSprime hSodd
  let M := ∏ i, p i
  have hMpos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact lt_of_lt_of_le (by norm_num) (hp3 i)
  have hpOdd : ∀ i, Odd (p i) := by
    intro i
    exact Nat.coprime_two_right.mp (hpTwo i)
  have hscaledCard := card_powerTwoScaledGlobalCenterSafeResidues
    p v e hpOdd hMpos
  refine ⟨M, hMpos, hprod, ?_⟩
  intro T
  have hsubset : replicatedPowerTwoScaledGlobalCenterSafeResidues p v e T ⊆
      protectedCandidates C a qmod step (T * M) := by
    intro t htRep
    obtain ⟨z, hzProd, rfl⟩ := Finset.mem_image.mp htRep
    have hzT := Finset.mem_range.mp (Finset.mem_product.mp hzProd).1
    have hzSafe := (Finset.mem_product.mp hzProd).2
    have hzData := Finset.mem_filter.mp hzSafe
    let y := (2 ^ e * z.2) % M
    have hySafe : y ∈ globalCenterSafeResidues p v := by
      simpa [powerTwoScaledGlobalCenterSafeResidues, M, y] using hzData.2
    have hyData := Finset.mem_filter.mp hySafe
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hzlt := Finset.mem_range.mp hzData.1
      dsimp [M]
      nlinarith
    · intro u huC hbad
      obtain ⟨q, hqQ, himp⟩ := hcover u huC
      have hform := himp (z.2 + M * z.1) hbad
      have hqne : q ≠ 1 := by have := hQ3 q hqQ; omega
      let prime := q.minFac
      have hprimeS : prime ∈ S := by
        apply (mem_centerPrimeFactors_iff Q prime).mpr
        exact ⟨q, hqQ, rfl⟩
      obtain ⟨i, hpi⟩ := hEnumCovers prime hprimeS
      have hsafeI := hyData.2 i
      have hpM : p i ∣ M := by
        dsimp [M]
        exact Finset.dvd_prod_of_mem p (by simp)
      have hylt : y < M := Finset.mem_range.mp hyData.1
      have hbaseModM : 2 ^ e * (z.2 + M * z.1) ≡ y [MOD M] := by
        change (2 ^ e * (z.2 + M * z.1)) % M = y % M
        rw [Nat.mod_eq_of_lt hylt]
        dsimp [y]
        rw [show 2 ^ e * (z.2 + M * z.1) =
          2 ^ e * z.2 + M * (2 ^ e * z.1) by ring]
        exact Nat.add_mul_mod_self_left _ _ _
      have hbaseMod : 2 ^ e * (z.2 + M * z.1) ≡ y [MOD p i] :=
        Nat.ModEq.of_dvd hpM hbaseModM
      have hleftMod : 4 * (2 ^ e * (z.2 + M * z.1)) + 1 ≡
          4 * y + 1 [MOD p i] :=
        (Nat.ModEq.refl 4).mul hbaseMod |>.add (Nat.ModEq.refl 1)
      have hrightMod : v + 1 + 2 * (2 ^ e * (z.2 + M * z.1)) ≡
          v + 1 + 2 * y [MOD p i] :=
        (Nat.ModEq.refl (v + 1)).add <|
          (Nat.ModEq.refl 2).mul hbaseMod
      have hprimeDvd : prime ∣ q := Nat.minFac_dvd q
      split at hform
      · apply hsafeI.2
        have hpActual : p i ∣ v + 1 + 2 * (2 ^ e * (z.2 + M * z.1)) := by
          simpa [hpi] using dvd_trans hprimeDvd hform
        exact (hrightMod.dvd_iff (dvd_refl (p i))).mp hpActual
      · apply hsafeI.1
        have hpActual : p i ∣ 4 * (2 ^ e * (z.2 + M * z.1)) + 1 := by
          simpa [hpi] using dvd_trans hprimeDvd hform
        exact (hleftMod.dvd_iff (dvd_refl (p i))).mp hpActual
  have hcard := Finset.card_le_card hsubset
  have hrepCard := card_replicatedPowerTwoScaledGlobalCenterSafeResidues
    p v e T hMpos
  have hbaseScaled := Nat.mul_le_mul_left T hsafeBound
  calc
    2 * (T * M) = T * (2 * (∏ i, p i)) := by dsimp [M]; ring
    _ ≤ T * ((S.card + 1) * (S.card + 2) *
        (globalCenterSafeResidues p v).card) := hbaseScaled
    _ = (S.card + 1) * (S.card + 2) *
        (replicatedPowerTwoScaledGlobalCenterSafeResidues p v e T).card := by
      rw [hrepCard, hscaledCard]
      ring
    _ ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C a qmod step (T * M)).card :=
      Nat.mul_le_mul_left _ hcard

end Research
/-!
# Near-half center protection with a power-of-two enlarged block period
-/

namespace Research

open scoped BigOperators

/-- An odd multiplier cannot supply any factor from a power of two.  This is
used to recover the aligned factor `A` from divisibility by both
`A * 2^s` and `A * odd`. -/
lemma dvd_base_of_dvd_base_mul_twoPow_and_odd
    (g A s z : ℕ) (hgp : g ∣ A * 2 ^ s) (hgz : g ∣ A * z)
    (hz : Odd z) :
    g ∣ A := by
  have hcop : (2 ^ s).Coprime z :=
    (Nat.coprime_two_left.mpr hz).pow_left s
  have hgd : g ∣ (A * 2 ^ s).gcd (A * z) := Nat.dvd_gcd hgp hgz
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgd
  exact hgd

/-- Outside a distinguished block, suppose every reduced modulus for the
larger period `4 n_K 2^e` is odd and no selected value divides that period.
Then the two aligned center families retain the standard polynomial protected
count, with their center forms evaluated at `2^e t`. -/
theorem exists_exact_scaled_powerTwo_nearHalf_outsideBlock_candidates
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (_hmono : StrictMono n)
    (K H L J X r v e : ℕ) (B : Finset ℕ) (_hKH : K < H)
    (hL : L < n K)
    (hX : X = r + (2 * n K) * v) (hv : Even v)
    (hrUpper : r ≤ n K + L)
    (_hsRWindow : n K + L - r < L + 1 + J)
    (hoddOutside : ∀ j, K < j → j < H → j ∉ B →
      Odd (n j / (n j).gcd ((4 * n K) * 2 ^ e)))
    (hnoDvdOutside : ∀ j, K < j → j < H → j ∉ B →
      ¬n j ∣ (4 * n K) * 2 ^ e) :
    let A := n K - L
    let W := L + 1 + J
    let p := (4 * n K) * 2 ^ e
    let sR := n K + L - r
    let C := nearHalfOutsideBlockCenterConditions
      n K H W A X p L sR B
    let Q := nearHalfOutsideBlockCenterReducedModuli
      n K H W A X p L sR B
    let S := centerPrimeFactors Q
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p (T * M)).card := by
  classical
  let A := n K - L
  let W := L + 1 + J
  let p := (4 * n K) * 2 ^ e
  let sR := n K + L - r
  let C := nearHalfOutsideBlockCenterConditions
    n K H W A X p L sR B
  let Q := nearHalfOutsideBlockCenterReducedModuli
    n K H W A X p L sR B
  have hn := hpos K
  have hcenterLeft : A + L = n K := by dsimp [A]; omega
  have hvOdd : Odd (v + 1) := by
    obtain ⟨z, hz⟩ := hv
    exact ⟨z, by omega⟩
  have hcenterRight : A + sR + X = 2 * n K * (v + 1) := by
    have hAr : A + L = n K := hcenterLeft
    have hsrr : sR + r = n K + L := by dsimp [sR]; omega
    rw [hX]
    calc
      A + sR + (r + 2 * n K * v) =
          2 * n K + 2 * n K * v := by omega
      _ = 2 * n K * (v + 1) := by ring
  have hQdata : ∀ q ∈ Q, Odd q ∧ 3 ≤ q := by
    intro q hqQ
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hqQ
    have huOldC := (Finset.mem_filter.mp huC).1
    have huNotB := (Finset.mem_filter.mp huC).2
    have huCompat := (Finset.mem_filter.mp huOldC).1
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
    have hjData := Finset.mem_filter.mp huPair.1
    have hjH := Finset.mem_range.mp hjData.1
    have hKj := hjData.2
    have hodd := hoddOutside u.1.1 hKj hjH huNotB
    refine ⟨by simpa [twoWindowModulus, p] using hodd, ?_⟩
    let g := (n u.1.1).gcd p
    let q0 := n u.1.1 / g
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left p (hpos u.1.1)
    have hgd : g ∣ n u.1.1 := by dsimp [g]; exact Nat.gcd_dvd_left _ _
    have hfac : n u.1.1 = g * q0 := by
      dsimp [q0]
      exact (Nat.mul_div_cancel' hgd).symm
    have hqpos : 0 < q0 := by
      dsimp [q0, g]
      exact Nat.div_pos (Nat.gcd_le_left p (hpos u.1.1)) hgpos
    have hqne : q0 ≠ 1 := by
      intro heq
      apply hnoDvdOutside u.1.1 hKj hjH huNotB
      rw [hfac, heq, mul_one]
      dsimp [g, p]
      exact Nat.gcd_dvd_right _ _
    have hqodd : Odd q0 := by
      simpa [q0, g, p, twoWindowModulus] using hodd
    change 3 ≤ n u.1.1 / (n u.1.1).gcd p
    change 3 ≤ q0
    obtain ⟨z, hz⟩ := hqodd
    omega
  apply exists_exact_period_with_scaled_polynomially_many_powerTwo_centers
    Q C (fun u => u.2) (twoWindowOffset A X) (twoWindowModulus n)
      p v e
  · exact fun q hq => (hQdata q hq).2
  · exact fun q hq => (hQdata q hq).1
  · intro u huC
    have huOldC := (Finset.mem_filter.mp huC).1
    let q0 := twoWindowModulus n u /
      (twoWindowModulus n u).gcd p
    refine ⟨q0, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u, huC, rfl⟩
    · intro t hbad
      have huCompat := (Finset.mem_filter.mp huOldC).1
      have huCenter := (Finset.mem_filter.mp huOldC).2
      have huComp := (Finset.mem_filter.mp huCompat).2
      let g := (n u.1.1).gcd p
      have hg : 0 < g := Nat.gcd_pos_of_pos_left p (hpos u.1.1)
      have hqFactor : n u.1.1 = g * q0 := by
        dsimp [g, q0]
        exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      rcases huCenter with hleft | hright
      · have hside : u.2 = false := hleft.1
        have hoff : u.1.2 = L := hleft.2
        have hgN : g ∣ n K := by
          simpa [g, p, twoWindowModulus, twoWindowOffset,
            A, hside, hoff, hcenterLeft] using huComp
        let u0 := n K / g
        have hnFactor : n K = g * u0 := by
          dsimp [u0]
          exact (Nat.mul_div_cancel' hgN).symm
        have hcop : q0.Coprime u0 := by
          dsimp [q0, u0, g]
          exact coprime_reduced_modulus_factor
            (n u.1.1) p (n K) (hpos u.1.1) hgN
              (by dsimp [p]; exact ⟨4 * 2 ^ e, by ring⟩)
        simp only [hside, Bool.false_eq_true, ↓reduceIte]
        apply (left_center_divisibility_iff_reduced
          (n u.1.1) (n K) g q0 u0 (2 ^ e * t)
            hg hqFactor hnFactor hcop).mp
        simpa [twoWindowModulus, twoWindowOffset, p, A,
          hside, hoff, hcenterLeft, mul_assoc] using hbad
      · have hside : u.2 = true := hright.1
        have hoff : u.1.2 = sR := hright.2
        have hgAligned : g ∣ 2 * n K * (v + 1) := by
          simpa [g, p, twoWindowModulus, twoWindowOffset,
            A, sR, hside, hoff, hcenterRight] using huComp
        have hgPeriod : g ∣ (2 * n K) * 2 ^ (e + 1) := by
          have hgp : g ∣ p := by
            dsimp [g]
            exact Nat.gcd_dvd_right _ _
          rw [show (2 * n K) * 2 ^ (e + 1) = p by
            dsimp [p]
            rw [pow_succ]
            ring]
          exact hgp
        have hgTwo : g ∣ 2 * n K :=
          dvd_base_of_dvd_base_mul_twoPow_and_odd
            g (2 * n K) (e + 1) (v + 1) hgPeriod hgAligned hvOdd
        let u0 := (2 * n K) / g
        have htwoFactor : 2 * n K = g * u0 := by
          dsimp [u0]
          exact (Nat.mul_div_cancel' hgTwo).symm
        have hcop : q0.Coprime u0 := by
          dsimp [q0, u0, g]
          exact coprime_reduced_modulus_factor
            (n u.1.1) p (2 * n K) (hpos u.1.1) hgTwo
              (by dsimp [p]; exact ⟨2 * 2 ^ e, by ring⟩)
        simp only [hside, ite_true]
        apply (right_center_divisibility_iff_reduced
          (n u.1.1) g q0 u0 v (2 ^ e * t)
            hg hqFactor hcop).mp
        have haligned : A + u.1.2 + X + p * t =
            g * u0 * (v + 1 + 2 * (2 ^ e * t)) := by
          rw [hoff, hcenterRight, ← htwoFactor]
          dsimp [p]
          ring
        simpa [twoWindowModulus, twoWindowOffset, hside, haligned]
          using hbad

end Research
/-!
# A maximal recurrent two-adic level in every bounded sequence
-/

namespace Research

open Filter

/-- A natural-valued function which is eventually bounded has a largest value
that occurs frequently; all sufficiently late values are at most it. -/
theorem exists_maximal_frequent_nat_value
    (f : ℕ → ℕ) (V : ℕ) (hV : ∀ᶠ k : ℕ in atTop, f k ≤ V) :
    ∃ s ≤ V, (∀ᶠ k : ℕ in atTop, f k ≤ s) ∧
      (∃ᶠ k : ℕ in atTop, f k = s) := by
  induction V with
  | zero =>
      refine ⟨0, le_rfl, hV, ?_⟩
      have heq : ∀ᶠ k : ℕ in atTop, f k = 0 := by
        filter_upwards [hV] with k hk
        omega
      exact heq.frequently
  | succ V ih =>
      by_cases htop : ∃ᶠ k : ℕ in atTop, f k = V + 1
      · exact ⟨V + 1, le_rfl, hV, htop⟩
      · have hnot : ∀ᶠ k : ℕ in atTop, f k ≠ V + 1 :=
          Filter.not_frequently.mp htop
        have hsmall : ∀ᶠ k : ℕ in atTop, f k ≤ V := by
          filter_upwards [hV, hnot] with k hkV hkne
          omega
        obtain ⟨s, hsV, hsBound, hsFreq⟩ := ih hsmall
        exact ⟨s, hsV.trans (Nat.le_succ V), hsBound, hsFreq⟩

/-- For a positive sequence of uniformly bounded two-adic order, frequently a
selected target lies on a maximal recurrent level and has no later exact
double. -/
theorem frequently_noDouble_at_maximal_frequent_twoAdicLevel
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V) :
    ∃ s ≤ V,
      (∀ᶠ k : ℕ in atTop, twoAdicOrder (n k) ≤ s) ∧
      (∃ᶠ K : ℕ in atTop,
        twoAdicOrder (n K) = s ∧
          ∀ j, K < j → n j ≠ 2 * n K) := by
  have hbound : ∀ᶠ k : ℕ in atTop, twoAdicOrder (n k) ≤ V :=
    Filter.Eventually.of_forall hV
  obtain ⟨s, hsV, hsBound, hsFreq⟩ :=
    exists_maximal_frequent_nat_value
      (fun k => twoAdicOrder (n k)) V hbound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsBound
  have hgood : ∀ᶠ K : ℕ in atTop,
      twoAdicOrder (n K) = s →
        ∀ j, K < j → n j ≠ 2 * n K := by
    apply Filter.eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro K hNK hKs j hKj hj
    have hjBound : twoAdicOrder (n j) ≤ s :=
      hN j (hNK.trans hKj.le)
    have hjOrder : twoAdicOrder (n j) = s + 1 := by
      rw [hj, twoAdicOrder_two_mul (n K) (hpos K), hKs]
    omega
  refine ⟨s, hsV, hsBound, ?_⟩
  exact (hsFreq.and_eventually hgood).mono fun K hK =>
    ⟨hK.1, hK.2 hK.1⟩

end Research
/-!
# Reversing a below-half near-half shift
-/

namespace Research

/-- At an odd multiple congruent to the root modulo `4n`, a nonempty finite
chain contributes exactly its root term. -/
theorem dyadicChainCoeff_at_root_add_four_mul
    (n R z : ℕ) (hn : 0 < n) (hR : 0 < R) :
    dyadicChainCoeff n R (n + 4 * n * z) = 1 := by
  unfold dyadicChainCoeff
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one]
    unfold fibLambertCoeff
    split
    · rw [show n + 4 * n * z = n + (2 * n) * (2 * z) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp
    · rw [show n + 4 * n * z = n + (4 * n) * z by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp
  · intro j hj hjne
    apply fibLambertCoeff_eq_zero_of_not_dvd
    intro hdvd
    have hjpos : 0 < j := Nat.pos_of_ne_zero hjne
    have htwoPow : 2 ∣ 2 ^ j := by
      simpa using Nat.pow_dvd_pow 2 hjpos
    have hfactor : n + 4 * n * z = n * (1 + 4 * z) := by ring
    have hpowDvd : 2 ^ j ∣ 1 + 4 * z := by
      apply (Nat.mul_dvd_mul_iff_left hn).mp
      rw [hfactor] at hdvd
      exact hdvd
    have htwoOdd : 2 ∣ 1 + 4 * z := htwoPow.trans hpowDvd
    obtain ⟨a, ha⟩ := htwoOdd
    omega
  · intro hnot
    exfalso
    apply hnot
    simp [hR]

/-- A translated root neighborhood is still a single-spike finite-chain word. -/
theorem dyadicChainCoeff_local_root_add_four_mul_formula
    (n R W z t : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hW : W < n) (ht : t < 2 * W + 1) :
    dyadicChainCoeff n R (n - W + t + 4 * n * z) =
      if t = W then 1 else 0 := by
  by_cases htw : t = W
  · subst t
    rw [show n - W + W + 4 * n * z = n + 4 * n * z by omega,
      dyadicChainCoeff_at_root_add_four_mul n R z hn hR]
    simp
  · apply Eq.trans (dyadicChainCoeff_eq_zero_of_not_dvd n R _ ?_)
      (by simp [htw])
    intro hdvd
    have hnPeriod : n ∣ 4 * n * z := by exact ⟨4 * z, by ring⟩
    have hdvd' : n ∣ (n - W + t) + 4 * n * z := by
      simpa [add_assoc] using hdvd
    have hnBase : n ∣ n - W + t :=
      (Nat.dvd_add_iff_left hnPeriod).mpr hdvd'
    have hpos : 0 < n - W + t := by omega
    have hlt : n - W + t < 2 * n := by omega
    have hne : n - W + t ≠ n := by omega
    exact not_dvd_of_pos_lt_two_mul_ne n _ hpos hlt hne hnBase

/-- If a near-half prefix multiple lands below the half point, reverse the
comparison.  The low window is then entirely below the chain root, while the
high window is a `4n`-translate of the root neighborhood.  This gives an
isolated unit mismatch without paying the half-grid displacement as a window
radius. -/
theorem reverse_belowHalf_dyadicChain_sandwiched_pattern
    (n R w X r v : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hX : X = r + (2 * n) * v) (hv : Even v)
    (_hrpos : 0 < r) (hrn : r < n)
    (hwr : w < r) (hw : w < n - r) :
    let A := n - r - w
    (0 < A) ∧
    (∀ s < w, dyadicChainCoeff n R (A + s + X) =
      dyadicChainCoeff n R (A + s)) ∧
    dyadicChainCoeff n R (A + w + X) ≠
      dyadicChainCoeff n R (A + w) ∧
    (∀ s < w, dyadicChainCoeff n R (A + w + 1 + s + X) =
      dyadicChainCoeff n R (A + w + 1 + s)) := by
  let A := n - r - w
  obtain ⟨z, hz⟩ := hv
  have hterm : (2 * n) * v = 4 * n * z := by rw [hz]; ring
  have hAeq : A + r + w = n := by dsimp [A]; omega
  have hshift (t : ℕ) (_ht : t < 2 * w + 1) :
      A + t + X = n - w + t + 4 * n * z := by
    rw [hX, hterm]
    omega
  have hlowPos (t : ℕ) : 0 < A + t := by dsimp [A]; omega
  have hlowLt (t : ℕ) (ht : t < 2 * w + 1) : A + t < n := by
    dsimp [A]
    omega
  have hlowZero (t : ℕ) (ht : t < 2 * w + 1) :
      dyadicChainCoeff n R (A + t) = 0 := by
    apply dyadicChainCoeff_eq_zero_of_not_dvd
    intro hdvd
    exact (Nat.not_dvd_of_pos_of_lt (hlowPos t) (hlowLt t ht)) hdvd
  have hhigh (t : ℕ) (ht : t < 2 * w + 1) :
      dyadicChainCoeff n R (A + t + X) = if t = w then 1 else 0 := by
    rw [hshift t ht]
    exact dyadicChainCoeff_local_root_add_four_mul_formula
      n R w z t hn hR (by omega) ht
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro s hs
    rw [hhigh s (by omega), hlowZero s (by omega)]
    simp [show s ≠ w by omega]
  · rw [hhigh w (by omega), hlowZero w (by omega)]
    simp
  · intro s hs
    let t := w + 1 + s
    have ht : t < 2 * w + 1 := by dsimp [t]; omega
    have htw : t ≠ w := by dsimp [t]; omega
    rw [show n - r - w + w + 1 + s = A + t by
      dsimp [A, t]
      omega]
    rw [hhigh t ht, hlowZero t ht]
    simp [htw]

end Research
/-!
# Exact below-half residues and reverse isolation without a parity restriction
-/

namespace Research

/-- At every positive odd multiple of the root, a nonempty finite dyadic chain
has exactly its root contribution.  For an odd root the sign records the parity
of the half-period quotient. -/
theorem dyadicChainCoeff_at_root_add_two_mul
    (n R v : ℕ) (hn : 0 < n) (hR : 0 < R) :
    dyadicChainCoeff n R (n + (2 * n) * v) =
      if Even n ∨ Even v then 1 else -1 := by
  unfold dyadicChainCoeff
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one]
    unfold fibLambertCoeff
    by_cases hen : Even n
    · simp only [hen, if_pos, true_or]
      rw [show n + 2 * n * v = n + (2 * n) * v by rfl,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp
    · simp only [hen, false_or]
      by_cases hev : Even v
      · obtain ⟨z, hz⟩ := hev
        have hev' : Even v := ⟨z, hz⟩
        have heq : n + 2 * n * v = n + (4 * n) * z := by rw [hz]; ring
        rw [heq, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt (show n < 4 * n by omega)]
        simp [hev']
      · have hov : Odd v := Nat.not_even_iff_odd.mp hev
        obtain ⟨z, hz⟩ := hov
        have heq : n + 2 * n * v = 3 * n + (4 * n) * z := by
          rw [hz]
          ring
        rw [heq, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt (show 3 * n < 4 * n by omega)]
        simp [hev, show 3 * n ≠ n by omega]
  · intro j hj hjne
    apply fibLambertCoeff_eq_zero_of_not_dvd
    intro hdvd
    have hjpos : 0 < j := Nat.pos_of_ne_zero hjne
    have htwoPow : 2 ∣ 2 ^ j := by
      simpa using Nat.pow_dvd_pow 2 hjpos
    have hfactor : n + (2 * n) * v = n * (1 + 2 * v) := by ring
    have hpowDvd : 2 ^ j ∣ 1 + 2 * v := by
      apply (Nat.mul_dvd_mul_iff_left hn).mp
      rw [hfactor] at hdvd
      exact hdvd
    have htwoOdd : 2 ∣ 1 + 2 * v := htwoPow.trans hpowDvd
    obtain ⟨a, ha⟩ := htwoOdd
    omega
  · intro hnot
    exfalso
    apply hnot
    simp [hR]

/-- The translated root neighborhood formula with an arbitrary half-period
quotient. -/
theorem dyadicChainCoeff_local_root_add_two_mul_formula
    (n R W v t : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hW : W < n) (ht : t < 2 * W + 1) :
    dyadicChainCoeff n R (n - W + t + (2 * n) * v) =
      if t = W then (if Even n ∨ Even v then 1 else -1) else 0 := by
  by_cases htw : t = W
  · subst t
    rw [show n - W + W + 2 * n * v = n + (2 * n) * v by omega,
      dyadicChainCoeff_at_root_add_two_mul n R v hn hR]
    simp
  · apply Eq.trans (dyadicChainCoeff_eq_zero_of_not_dvd n R _ ?_)
      (by simp [htw])
    intro hdvd
    have hnPeriod : n ∣ (2 * n) * v := ⟨2 * v, by ring⟩
    have hdvd' : n ∣ (n - W + t) + (2 * n) * v := by
      simpa [add_assoc] using hdvd
    have hnBase : n ∣ n - W + t :=
      (Nat.dvd_add_iff_left hnPeriod).mpr hdvd'
    exact not_dvd_of_pos_lt_two_mul_ne n _ (by omega) (by omega)
      (by omega) hnBase

/-- Reverse isolation for a below-half residue requires no parity hypothesis on
`v`; the central high coefficient is `±1`, hence still a genuine mismatch. -/
theorem reverse_belowHalf_dyadicChain_sandwiched_pattern_anyParity
    (n R w X r v : ℕ) (hn : 0 < n) (hR : 0 < R)
    (hX : X = r + (2 * n) * v)
    (_hrpos : 0 < r) (hrn : r < n)
    (hwr : w < r) (hw : w < n - r) :
    let A := n - r - w
    (0 < A) ∧
    (∀ s < w, dyadicChainCoeff n R (A + s + X) =
      dyadicChainCoeff n R (A + s)) ∧
    dyadicChainCoeff n R (A + w + X) ≠
      dyadicChainCoeff n R (A + w) ∧
    (∀ s < w, dyadicChainCoeff n R (A + w + 1 + s + X) =
      dyadicChainCoeff n R (A + w + 1 + s)) := by
  let A := n - r - w
  have hAeq : A + r + w = n := by dsimp [A]; omega
  have hshift (t : ℕ) (_ht : t < 2 * w + 1) :
      A + t + X = n - w + t + (2 * n) * v := by
    rw [hX]
    omega
  have hlowPos (t : ℕ) : 0 < A + t := by dsimp [A]; omega
  have hlowLt (t : ℕ) (ht : t < 2 * w + 1) : A + t < n := by
    dsimp [A]
    omega
  have hlowZero (t : ℕ) (ht : t < 2 * w + 1) :
      dyadicChainCoeff n R (A + t) = 0 := by
    apply dyadicChainCoeff_eq_zero_of_not_dvd
    exact Nat.not_dvd_of_pos_of_lt (hlowPos t) (hlowLt t ht)
  have hhigh (t : ℕ) (ht : t < 2 * w + 1) :
      dyadicChainCoeff n R (A + t + X) =
        if t = w then (if Even n ∨ Even v then 1 else -1) else 0 := by
    rw [hshift t ht]
    exact dyadicChainCoeff_local_root_add_two_mul_formula
      n R w v t hn hR (by omega) ht
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro s hs
    rw [hhigh s (by omega), hlowZero s (by omega)]
    simp [show s ≠ w by omega]
  · rw [hhigh w (by omega), hlowZero w (by omega)]
    by_cases hpar : Even n ∨ Even v <;> simp [hpar]
  · intro s hs
    let t := w + 1 + s
    have ht : t < 2 * w + 1 := by dsimp [t]; omega
    have htw : t ≠ w := by dsimp [t]; omega
    rw [show n - r - w + w + 1 + s = A + t by
      dsimp [A, t]
      omega]
    rw [hhigh t ht, hlowZero t ht]
    simp [htw]

/-- If the quotient of `2n` by its gcd with `P` is odd and at least three,
there is a positive multiple of `P` whose residue modulo `2n` lies strictly
below `n`, at exact displacement half the gcd. -/
theorem exists_exact_belowHalf_multiplier_of_odd_reduced_twoPeriod
    (P n : ℕ) (hn : 0 < n)
    (hodd : Odd ((2 * n) / (2 * n).gcd P))
    (hthree : 3 ≤ (2 * n) / (2 * n).gcd P) :
    let d := (2 * n).gcd P
    ∃ X r v : ℕ,
      P ∣ X ∧ X < (2 * n) * P ∧
      X = r + (2 * n) * v ∧
      0 < r ∧ r < n ∧
      2 * (n - r) = d := by
  let d := (2 * n).gcd P
  let q := (2 * n) / d
  have htwo : 0 < 2 * n := by omega
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.gcd_pos_of_pos_left P htwo
  have hdTwo : d ∣ 2 * n := by dsimp [d]; exact Nat.gcd_dvd_left _ _
  have hdP : d ∣ P := by dsimp [d]; exact Nat.gcd_dvd_right _ _
  have hfac : d * q = 2 * n := by
    dsimp [q]
    exact Nat.mul_div_cancel' hdTwo
  have hqodd : Odd q := by simpa [q, d] using hodd
  have hqthree : 3 ≤ q := by simpa [q, d] using hthree
  have hdEven : Even d := by
    apply Nat.not_odd_iff_even.mp
    intro hdOdd
    have hprodOdd : Odd (d * q) := hdOdd.mul hqodd
    rw [hfac] at hprodOdd
    exact (Nat.not_odd_iff_even.mpr ⟨n, by ring⟩) hprodOdd
  obtain ⟨d0, hd0⟩ := hdEven
  let k := (q - 1) / 2
  have hkpos : 0 < k := by dsimp [k]; omega
  have hklt : k < q := by dsimp [k]; omega
  have hqpos : 0 < q := by omega
  let P' := P / d
  have hPfac : d * P' = P := by
    dsimp [P']
    exact Nat.mul_div_cancel' hdP
  have hcop : P'.Coprime q := by
    have hc := Nat.coprime_div_gcd_div_gcd (m := 2 * n) (n := P) hdpos
    exact hc.symm
  obtain ⟨u, huq, hu⟩ :=
    Nat.exists_mul_mod_eq_of_coprime k hcop (Nat.ne_of_gt hqpos)
  have hkmod : k % q = k := Nat.mod_eq_of_lt hklt
  rw [hkmod] at hu
  let r := d * k
  let X := P * u
  have hrmod : r = X % (2 * n) := by
    dsimp [r, X]
    rw [← hPfac, ← hfac, mul_assoc, Nat.mul_mod_mul_left, hu]
  have hrpos : 0 < r := mul_pos hdpos hkpos
  have hqform : q = 2 * k + 1 := by
    obtain ⟨a, ha⟩ := hqodd
    dsimp [k]
    omega
  have hsum : 2 * r + d = 2 * n := by
    dsimp [r]
    rw [← hfac, hqform]
    ring
  have hrn : r < n := by omega
  let v := X / (2 * n)
  have hdecomp : X = r + (2 * n) * v := by
    have hx := Nat.mod_add_div X (2 * n)
    rw [← hrmod] at hx
    simpa [v] using hx.symm
  have hPpos : 0 < P := by
    by_contra hnot
    have hPzero : P = 0 := by omega
    dsimp [d, q] at hqthree
    simp only [hPzero, Nat.gcd_zero_right] at hqthree
    rw [Nat.div_self htwo] at hqthree
    omega
  have hqle : q ≤ 2 * n := Nat.div_le_self _ _
  have hXbound : X < (2 * n) * P := by
    dsimp [X]
    calc
      P * u < P * q := Nat.mul_lt_mul_of_pos_left huq hPpos
      _ ≤ P * (2 * n) := Nat.mul_le_mul_left P hqle
      _ = (2 * n) * P := by ring
  have hdist : 2 * (n - r) = d := by omega
  exact ⟨X, r, v, ⟨u, rfl⟩, hXbound, hdecomp,
    hrpos, hrn, hdist⟩

end Research
/-!
# Below-half reverse package from an odd reduced sharp period
-/

namespace Research

/-- Oddness of the quotient after removing a gcd is equivalent to saying that
all factors of two in the numerator are already available in the denominator;
this is the converse direction to `odd_div_gcd_of_twoAdicOrder_le`. -/
theorem twoAdicOrder_le_of_odd_div_gcd
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : Odd (a / a.gcd b)) :
    twoAdicOrder a ≤ twoAdicOrder b := by
  by_contra hnot
  have hlt : twoAdicOrder b < twoAdicOrder a := by omega
  have htwoG : 2 * b.gcd a ∣ a :=
    (two_mul_gcd_dvd_iff_twoAdicOrder_lt b a hb ha).mpr hlt
  let g := a.gcd b
  let q := a / g
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hfac : g * q = a := by
    dsimp [q]
    exact Nat.mul_div_cancel' hga
  obtain ⟨z, hz⟩ := htwoG
  have hqeven : q = 2 * z := by
    have heq : g * q = g * (2 * z) := by
      calc
        g * q = a := hfac
        _ = 2 * b.gcd a * z := hz
        _ = g * (2 * z) := by dsimp [g]; rw [Nat.gcd_comm b a]; ring
    exact Nat.mul_left_cancel hgpos heq
  have : Even q := ⟨z, by rw [hqeven]; ring⟩
  exact (Nat.not_even_iff_odd.mpr (by simpa [q, g] using hodd)) this

/-- An odd reduced sharp-period quotient forces the analogous quotient for
`2n` to be odd. -/
theorem odd_reduced_twoPeriod_of_odd_reduced_sharpPeriod
    (P n : ℕ) (hP : 0 < P) (hn : 0 < n)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P)) :
    Odd ((2 * n) / (2 * n).gcd P) := by
  have hsharpPos : 0 < fibLambertPeriod n := by
    unfold fibLambertPeriod
    split <;> omega
  have horderSharp : twoAdicOrder (fibLambertPeriod n) ≤
      twoAdicOrder P :=
    twoAdicOrder_le_of_odd_div_gcd
      (fibLambertPeriod n) P hsharpPos hP hodd
  have htwoDvd : 2 * n ∣ fibLambertPeriod n := by
    unfold fibLambertPeriod
    split_ifs
    · exact dvd_rfl
    · exact ⟨2, by ring⟩
  have horderTwo : twoAdicOrder (2 * n) ≤
      twoAdicOrder (fibLambertPeriod n) := by
    have hfac := (Nat.factorization_le_iff_dvd
      (by omega : 2 * n ≠ 0) (Nat.ne_of_gt hsharpPos)).mpr htwoDvd
    exact hfac 2
  apply odd_div_gcd_of_twoAdicOrder_le (2 * n) P (by omega) hP
  exact horderTwo.trans horderSharp

/-- If the odd reduced sharp period is genuinely new, the reduced `2n`
quotient is odd and at least three. -/
theorem odd_three_reduced_twoPeriod_of_new_odd_reduced_sharpPeriod
    (P n : ℕ) (hP : 0 < P) (hn : 0 < n)
    (hnew : ¬fibLambertPeriod n ∣ P)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P)) :
    Odd ((2 * n) / (2 * n).gcd P) ∧
      3 ≤ (2 * n) / (2 * n).gcd P := by
  have hoddTwo := odd_reduced_twoPeriod_of_odd_reduced_sharpPeriod
    P n hP hn hodd
  refine ⟨hoddTwo, ?_⟩
  have hqpos : 0 < (2 * n) / (2 * n).gcd P :=
    Nat.div_pos (Nat.gcd_le_left P (by omega))
      (Nat.gcd_pos_of_pos_left P (by omega))
  have hqne : (2 * n) / (2 * n).gcd P ≠ 1 := by
    intro heq
    have hgEq : (2 * n).gcd P = 2 * n := by
      have hgd : (2 * n).gcd P ∣ 2 * n := Nat.gcd_dvd_left _ _
      have hfac := Nat.mul_div_cancel' hgd
      rw [heq, mul_one] at hfac
      exact hfac
    have htwoP : 2 * n ∣ P := by
      rw [← hgEq]
      exact Nat.gcd_dvd_right _ _
    exact not_two_mul_dvd_of_new_and_odd_reduced_sharpPeriod
      P n hn hnew hodd htwoP
  obtain ⟨z, hz⟩ := hoddTwo
  omega

/-- Doubling the first gcd argument can enlarge the gcd by at most a factor of
`2`. -/
theorem gcd_four_mul_dvd_two_mul_gcd_two_mul
    (n P : ℕ) :
    (4 * n).gcd P ∣ 2 * (2 * n).gcd P := by
  have hleft : (4 * n).gcd P ∣ 2 * (2 * n) := by
    rw [show 2 * (2 * n) = 4 * n by ring]
    exact Nat.gcd_dvd_left _ _
  have hright : (4 * n).gcd P ∣ 2 * P :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right (4 * n) P) 2
  have hg := Nat.dvd_gcd hleft hright
  simpa [Nat.gcd_mul_left, mul_assoc] using hg

/-- Complete reverse target package.  A new odd reduced sharp period and any
radius shorter than one quarter of the `4n` prefix gcd give a below-half
prefix multiple and an isolated finite-chain unit mismatch. -/
theorem exists_oddReducedSharp_belowHalf_dyadicChain_window_package
    (P n R w : ℕ) (hP : 0 < P) (hn : 0 < n) (hR : 0 < R)
    (hnew : ¬fibLambertPeriod n ∣ P)
    (hodd : Odd (fibLambertPeriod n /
      (fibLambertPeriod n).gcd P))
    (hwindow : 4 * w < (4 * n).gcd P) :
    ∃ A X r v : ℕ,
      0 < A ∧ P ∣ X ∧ X < (2 * n) * P ∧
      X = r + (2 * n) * v ∧
      0 < r ∧ r < n ∧
      (∀ s < w, dyadicChainCoeff n R (A + s + X) =
        dyadicChainCoeff n R (A + s)) ∧
      dyadicChainCoeff n R (A + w + X) ≠
        dyadicChainCoeff n R (A + w) ∧
      (∀ s < w, dyadicChainCoeff n R (A + w + 1 + s + X) =
        dyadicChainCoeff n R (A + w + 1 + s)) := by
  have hq := odd_three_reduced_twoPeriod_of_new_odd_reduced_sharpPeriod
    P n hP hn hnew hodd
  obtain ⟨X, r, v, hPX, hXbound, hX, hrpos, hrn, hdist⟩ :=
    exists_exact_belowHalf_multiplier_of_odd_reduced_twoPeriod
      P n hn hq.1 hq.2
  let d := (2 * n).gcd P
  have hgDvd : (4 * n).gcd P ∣ 2 * d := by
    simpa [d] using gcd_four_mul_dvd_two_mul_gcd_two_mul n P
  have hgLe : (4 * n).gcd P ≤ 2 * d :=
    Nat.le_of_dvd (by omega) hgDvd
  have hwD : w < n - r := by
    have hfour : 4 * w < 4 * (n - r) := calc
      4 * w < (4 * n).gcd P := hwindow
      _ ≤ 2 * d := hgLe
      _ = 4 * (n - r) := by
        have hdistd : 2 * (n - r) = d := by simpa [d] using hdist
        rw [← hdistd]
        ring
    omega
  have hwr : w < r := by
    have hqthree := hq.2
    have hdpos : 0 < d := by
      dsimp [d]
      exact Nat.gcd_pos_of_pos_left P (by omega)
    have hfac : d * ((2 * n) / d) = 2 * n :=
      Nat.mul_div_cancel' (by dsimp [d]; exact Nat.gcd_dvd_left _ _)
    have hqthree' : 3 ≤ (2 * n) / d := by simpa [d] using hqthree
    have hmul := Nat.mul_le_mul_left d hqthree'
    have hthreeD : 3 * (n - r) ≤ n := by
      rw [hfac] at hmul
      rw [show d = 2 * (n - r) by omega] at hmul
      nlinarith
    omega
  obtain ⟨hA, hpre, hmid, hpost⟩ :=
    reverse_belowHalf_dyadicChain_sandwiched_pattern_anyParity
      n R w X r v hn hR hX hrpos hrn hwr hwD
  exact ⟨n - r - w, X, r, v, hA, hPX, hXbound, hX,
    hrpos, hrn, hpre, hmid, hpost⟩

end Research
/-!
# Polynomial CRT protection for two arbitrary invertible affine forms

The original center sieve used the two special forms `4t+1` and
`2t+(v+1)`.  This file records the invariant content: two affine forms whose
slopes are units modulo every odd reduced center modulus remove at most two
residues per canonical prime, with the same polynomial protected density.
-/

namespace Research

open scoped BigOperators

/-- Residues modulo `q` avoiding two affine divisibility conditions. -/
def affinePairSafeResidues
    (q a b c d : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun t =>
    (¬q ∣ b + a * t) ∧ (¬q ∣ d + c * t)

/-- Two affine forms with invertible slopes remove at most two residues. -/
theorem sub_two_le_card_affinePairSafeResidues
    (q a b c d : ℕ) (hq : 3 ≤ q)
    (ha : q.gcd a = 1) (hc : q.gcd c = 1) :
    q - 2 ≤ (affinePairSafeResidues q a b c d).card := by
  classical
  let B₁ := (Finset.range q).filter fun t => q ∣ b + a * t
  let B₂ := (Finset.range q).filter fun t => q ∣ d + c * t
  let B := (Finset.range q).filter fun t =>
    q ∣ b + a * t ∨ q ∣ d + c * t
  have hB₁ : B₁.card ≤ 1 := by
    dsimp [B₁]
    exact card_affine_bad_residues_le_one b a q (by omega) ha
  have hB₂ : B₂.card ≤ 1 := by
    dsimp [B₂]
    exact card_affine_bad_residues_le_one d c q (by omega) hc
  have hBunion : B = B₁ ∪ B₂ := by
    dsimp [B, B₁, B₂]
    rw [← Finset.filter_or]
  have hB : B.card ≤ 2 := by
    rw [hBunion]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := Finset.range q)
    (fun t => q ∣ b + a * t ∨ q ∣ d + c * t)
  have hsafe :
      ((Finset.range q).filter fun t =>
        ¬(q ∣ b + a * t ∨ q ∣ d + c * t)) =
        affinePairSafeResidues q a b c d := by
    ext t
    simp [affinePairSafeResidues]
  have hpart : B.card + (affinePairSafeResidues q a b c d).card = q := by
    rw [← hsafe]
    simpa [B] using hpartition
  omega

/-- Simultaneous affine-pair-safe residues in one product period. -/
def globalAffinePairSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (a b c d : ℕ) : Finset ℕ :=
  (Finset.range (∏ i, p i)).filter fun t =>
    ∀ i, (¬p i ∣ b + a * t) ∧ (¬p i ∣ d + c * t)

/-- The Cartesian product of local safe sets injects into the global CRT-safe
set. -/
theorem prod_card_affinePairSafeResidues_le_global
    {r : ℕ} (p : Fin r → ℕ) (a b c d : ℕ)
    (hp : ∀ i, 0 < p i)
    (hpair : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    (∏ i, (affinePairSafeResidues (p i) a b c d).card) ≤
      (globalAffinePairSafeResidues p a b c d).card := by
  classical
  let S : Finset (Fin r) := Finset.univ
  have hpne : ∀ i ∈ S, p i ≠ 0 := by
    intro i _
    exact Nat.ne_of_gt (hp i)
  have hpairS : Set.Pairwise S (fun i j => (p i).Coprime (p j)) := by
    intro i _ j _ hij
    exact hpair i j hij
  let α := ∀ i : Fin r,
    {x // x ∈ affinePairSafeResidues (p i) a b c d}
  let crt (x : α) : ℕ :=
    Nat.chineseRemainderOfFinset (fun i => (x i : ℕ)) p S hpne hpairS
  have hcrt_lt (x : α) : crt x < ∏ i, p i := by
    have h := Nat.chineseRemainderOfFinset_lt_prod
      (fun i => (x i : ℕ)) p hpne hpairS
    simpa [crt, S] using h
  have hcrt_safe (x : α) (i : Fin r) :
      (¬p i ∣ b + a * crt x) ∧ (¬p i ∣ d + c * crt x) := by
    have hz : crt x ≡ (x i : ℕ) [MOD p i] :=
      (Nat.chineseRemainderOfFinset
        (fun j => (x j : ℕ)) p S hpne hpairS).property i (by simp [S])
    have hx := Finset.mem_filter.mp (x i).property
    have hlin₁ : b + a * crt x ≡ b + a * (x i : ℕ) [MOD p i] :=
      (Nat.ModEq.refl b).add (hz.mul_left a)
    have hlin₂ : d + c * crt x ≡ d + c * (x i : ℕ) [MOD p i] :=
      (Nat.ModEq.refl d).add (hz.mul_left c)
    constructor
    · intro hdvd
      exact hx.2.1 ((hlin₁.dvd_iff dvd_rfl).mp hdvd)
    · intro hdvd
      exact hx.2.2 ((hlin₂.dvd_iff dvd_rfl).mp hdvd)
  let f : α → {t // t ∈ globalAffinePairSafeResidues p a b c d} := fun x =>
    ⟨crt x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hcrt_lt x), fun i => hcrt_safe x i⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    apply Subtype.ext
    have hzx : crt x ≡ (x i : ℕ) [MOD p i] :=
      (Nat.chineseRemainderOfFinset
        (fun j => (x j : ℕ)) p S hpne hpairS).property i (by simp [S])
    have hzy : crt y ≡ (y i : ℕ) [MOD p i] :=
      (Nat.chineseRemainderOfFinset
        (fun j => (y j : ℕ)) p S hpne hpairS).property i (by simp [S])
    have hcrt : crt x = crt y := congrArg Subtype.val hxy
    have hmod : (x i : ℕ) ≡ (y i : ℕ) [MOD p i] :=
      hzx.symm.trans (by simpa [hcrt] using hzy)
    have hxlt : (x i : ℕ) < p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp (x i).property).1
    have hylt : (y i : ℕ) < p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp (y i).property).1
    exact hmod.eq_of_lt_of_lt hxlt hylt
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [α, Fintype.card_pi, card_fib_member] using hcard

/-- Product lower bound for arbitrary affine-pair-safe CRT residues. -/
theorem prod_sub_two_le_globalAffinePairSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (a b c d : ℕ)
    (hp3 : ∀ i, 3 ≤ p i)
    (ha : ∀ i, (p i).gcd a = 1)
    (hc : ∀ i, (p i).gcd c = 1)
    (hpair : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    (∏ i, (p i - 2)) ≤
      (globalAffinePairSafeResidues p a b c d).card := by
  calc
    (∏ i, (p i - 2)) ≤
        ∏ i, (affinePairSafeResidues (p i) a b c d).card := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Nat.zero_le _
      · intro i hi
        exact sub_two_le_card_affinePairSafeResidues
          (p i) a b c d (hp3 i) (ha i) (hc i)
    _ ≤ (globalAffinePairSafeResidues p a b c d).card :=
      prod_card_affinePairSafeResidues_le_global p a b c d
        (fun i => lt_of_lt_of_le (by norm_num) (hp3 i)) hpair

/-- Enumerate a finite odd-prime family and obtain the usual polynomial density
for any two slopes which are units modulo those primes. -/
theorem exists_prime_enumeration_with_globalAffinePair_safe_bound_onto
    (S : Finset ℕ) (a b c d : ℕ)
    (hprime : ∀ z ∈ S, z.Prime)
    (hodd : ∀ z ∈ S, Odd z)
    (ha : ∀ z ∈ S, z.gcd a = 1)
    (hc : ∀ z ∈ S, z.gcd c = 1) :
    ∃ p : Fin S.card → ℕ,
      (∏ i, p i) = ∏ z ∈ S, z ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, 3 ≤ p i) ∧
      (∀ i j, i ≠ j → (p i).Coprime (p j)) ∧
      (∀ z ∈ S, ∃ i, p i = z) ∧
      2 * (∏ i, p i) ≤
        (S.card + 1) * (S.card + 2) *
          (globalAffinePairSafeResidues p a b c d).card := by
  classical
  let e : Fin S.card ≃ {x // x ∈ S} :=
    (Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans
      (Fintype.equivFin {x // x ∈ S}).symm
  let p : Fin S.card → ℕ := fun i => (e i : ℕ)
  have hpMem (i : Fin S.card) : p i ∈ S := (e i).property
  have hpPrime (i : Fin S.card) : (p i).Prime :=
    hprime (p i) (hpMem i)
  have hpOdd (i : Fin S.card) : Odd (p i) := hodd (p i) (hpMem i)
  have hp3 (i : Fin S.card) : 3 ≤ p i := by
    have h2 := (hpPrime i).two_le
    have hne : p i ≠ 2 := by
      intro heq
      have heven : Even (p i) := by rw [heq]; norm_num
      exact (Nat.not_even_iff_odd.mpr (hpOdd i)) heven
    omega
  have hpPair : ∀ i j, i ≠ j → (p i).Coprime (p j) := by
    intro i j hij
    apply (Nat.coprime_primes (hpPrime i) (hpPrime j)).mpr
    intro hpij
    apply hij
    exact e.injective (Subtype.ext hpij)
  have hprod : (∏ i, p i) = ∏ z ∈ S, z := by
    calc
      (∏ i, p i) = ∏ x : {x // x ∈ S}, (x : ℕ) :=
        Equiv.prod_comp e (fun x : {x // x ∈ S} => (x : ℕ))
      _ = ∏ z ∈ S, z := Finset.prod_coe_sort S (fun z => z)
  have hprodSub : (∏ i, (p i - 2)) = ∏ z ∈ S, (z - 2) := by
    calc
      (∏ i, (p i - 2)) =
          ∏ x : {x // x ∈ S}, ((x : ℕ) - 2) :=
        Equiv.prod_comp e (fun x : {x // x ∈ S} => ((x : ℕ) - 2))
      _ = ∏ z ∈ S, (z - 2) :=
        Finset.prod_coe_sort S (fun z => z - 2)
  have hpa : ∀ i, (p i).gcd a = 1 := fun i => ha (p i) (hpMem i)
  have hpc : ∀ i, (p i).gcd c = 1 := fun i => hc (p i) (hpMem i)
  have hsafe : (∏ i, (p i - 2)) ≤
      (globalAffinePairSafeResidues p a b c d).card :=
    prod_sub_two_le_globalAffinePairSafeResidues
      p a b c d hp3 hpa hpc hpPair
  have honto : ∀ z ∈ S, ∃ i, p i = z := by
    intro z hz
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hdensity := two_mul_prod_le_card_factor_mul_prod_sub_two S
    (fun z hz => by
      have hz2 := (hprime z hz).two_le
      have hzNe : z ≠ 2 := by
        intro h
        have : Even z := by rw [h]; norm_num
        exact (Nat.not_even_iff_odd.mpr (hodd z hz)) this
      omega)
  refine ⟨p, hprod, hpPrime, hp3, hpPair, honto, ?_⟩
  calc
    2 * (∏ i, p i) = 2 * (∏ z ∈ S, z) := by rw [hprod]
    _ ≤ (S.card + 1) * (S.card + 2) *
        (∏ z ∈ S, (z - 2)) := hdensity
    _ = (S.card + 1) * (S.card + 2) *
        (∏ i, (p i - 2)) := by rw [hprodSub]
    _ ≤ (S.card + 1) * (S.card + 2) *
        (globalAffinePairSafeResidues p a b c d).card :=
      Nat.mul_le_mul_left _ hsafe

/-- Repeat the affine-pair-safe set through `T` complete CRT periods. -/
def replicatedGlobalAffinePairSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (a b c d T : ℕ) : Finset ℕ :=
  ((Finset.range T).product
    (globalAffinePairSafeResidues p a b c d)).image fun z =>
      z.2 + (∏ i, p i) * z.1

lemma card_replicatedGlobalAffinePairSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (a b c d T : ℕ)
    (hM : 0 < ∏ i, p i) :
    (replicatedGlobalAffinePairSafeResidues p a b c d T).card =
      T * (globalAffinePairSafeResidues p a b c d).card := by
  classical
  unfold replicatedGlobalAffinePairSafeResidues
  rw [Finset.card_image_of_injOn]
  · simp
  · intro z hz w hw hzw
    have hzlt : z.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hz).2).1
    have hwlt : w.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hw).2).1
    have hrem := congrArg (fun x => x % (∏ i, p i)) hzw
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt,
      Nat.mod_eq_of_lt hwlt] at hrem
    have hblock : z.1 = w.1 := by
      change z.2 + (∏ i, p i) * z.1 =
        w.2 + (∏ i, p i) * w.1 at hzw
      rw [hrem] at hzw
      exact Nat.mul_left_cancel hM (Nat.add_left_cancel hzw)
    cases z
    cases w
    simp_all

/-- Scaled protected-candidate theorem for two arbitrary coherent affine
forms. -/
theorem exists_exact_period_with_scaled_polynomially_many_affinePair_centers
    {ι : Type*} [DecidableEq ι]
    (Q : Finset ℕ) (C : Finset ι) (side : ι → Bool)
    (offset qmod : ι → ℕ) (step a b c d : ℕ)
    (hQ3 : ∀ q ∈ Q, 3 ≤ q)
    (hQodd : ∀ q ∈ Q, Odd q)
    (hQa : ∀ q ∈ Q, q.gcd a = 1)
    (hQc : ∀ q ∈ Q, q.gcd c = 1)
    (hcover : ∀ u ∈ C, ∃ q ∈ Q, ∀ t,
      qmod u ∣ offset u + step * t →
        if side u then q ∣ d + c * t else q ∣ b + a * t) :
    let S := centerPrimeFactors Q
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C offset qmod step (T * M)).card := by
  classical
  let S := centerPrimeFactors Q
  have hSdata := centerPrimeFactors_prime_odd_ge_three Q hQ3 hQodd
  have hSprime : ∀ z ∈ S, z.Prime := fun z hz => (hSdata z hz).1
  have hSodd : ∀ z ∈ S, Odd z := fun z hz => (hSdata z hz).2.1
  have hSa : ∀ z ∈ S, z.gcd a = 1 := by
    intro z hz
    obtain ⟨q, hqQ, hqz⟩ := (mem_centerPrimeFactors_iff Q z).mp hz
    have hzd : z ∣ q := by simpa [hqz] using Nat.minFac_dvd q
    exact (Nat.Coprime.of_dvd_left hzd (hQa q hqQ)).gcd_eq_one
  have hSc : ∀ z ∈ S, z.gcd c = 1 := by
    intro z hz
    obtain ⟨q, hqQ, hqz⟩ := (mem_centerPrimeFactors_iff Q z).mp hz
    have hzd : z ∣ q := by simpa [hqz] using Nat.minFac_dvd q
    exact (Nat.Coprime.of_dvd_left hzd (hQc q hqQ)).gcd_eq_one
  obtain ⟨p, hprod, hpPrime, hp3, hpPair, honto, hsafeBound⟩ :=
    exists_prime_enumeration_with_globalAffinePair_safe_bound_onto
      S a b c d hSprime hSodd hSa hSc
  let M := ∏ i, p i
  have hMpos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact lt_of_lt_of_le (by norm_num) (hp3 i)
  refine ⟨M, hMpos, hprod, ?_⟩
  intro T
  have hsubset : replicatedGlobalAffinePairSafeResidues p a b c d T ⊆
      protectedCandidates C offset qmod step (T * M) := by
    intro t htRep
    obtain ⟨z, hzProd, rfl⟩ := Finset.mem_image.mp htRep
    have hzT := Finset.mem_range.mp (Finset.mem_product.mp hzProd).1
    have hzSafe := (Finset.mem_product.mp hzProd).2
    have hzData := Finset.mem_filter.mp hzSafe
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hzlt := Finset.mem_range.mp hzData.1
      dsimp [M]
      nlinarith
    · intro u huC hbad
      obtain ⟨q, hqQ, himp⟩ := hcover u huC
      have hform := himp (z.2 + M * z.1) hbad
      have hqne : q ≠ 1 := by have := hQ3 q hqQ; omega
      let prime := q.minFac
      have hprimeS : prime ∈ S :=
        (mem_centerPrimeFactors_iff Q prime).mpr ⟨q, hqQ, rfl⟩
      obtain ⟨i, hpi⟩ := honto prime hprimeS
      have hsafeI := hzData.2 i
      have hpM : p i ∣ M := by
        dsimp [M]
        exact Finset.dvd_prod_of_mem p (by simp)
      have hreduceA : p i ∣ b + a * z.2 ↔
          p i ∣ b + a * (z.2 + M * z.1) := by
        have hdvd : p i ∣ a * M * z.1 := by
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM a) z.1
        rw [show b + a * (z.2 + M * z.1) =
          a * M * z.1 + (b + a * z.2) by ring]
        exact Nat.dvd_add_iff_right hdvd
      have hreduceC : p i ∣ d + c * z.2 ↔
          p i ∣ d + c * (z.2 + M * z.1) := by
        have hdvd : p i ∣ c * M * z.1 := by
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM c) z.1
        rw [show d + c * (z.2 + M * z.1) =
          c * M * z.1 + (d + c * z.2) by ring]
        exact Nat.dvd_add_iff_right hdvd
      have hprimeDvd : prime ∣ q := Nat.minFac_dvd q
      split at hform
      · apply hsafeI.2
        rw [hreduceC]
        simpa [hpi] using dvd_trans hprimeDvd hform
      · apply hsafeI.1
        rw [hreduceA]
        simpa [hpi] using dvd_trans hprimeDvd hform
  have hcard := Finset.card_le_card hsubset
  have hrepCard := card_replicatedGlobalAffinePairSafeResidues
    p a b c d T hMpos
  have hbaseScaled := Nat.mul_le_mul_left T hsafeBound
  calc
    2 * (T * M) = T * (2 * (∏ i, p i)) := by dsimp [M]; ring
    _ ≤ T * ((S.card + 1) * (S.card + 2) *
        (globalAffinePairSafeResidues p a b c d).card) := hbaseScaled
    _ = (S.card + 1) * (S.card + 2) *
        (replicatedGlobalAffinePairSafeResidues p a b c d T).card := by
      rw [hrepCard]
      ring
    _ ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C offset qmod step (T * M)).card :=
      Nat.mul_le_mul_left _ hcard

end Research
/-!
# Center and exceptional-condition geometry for reverse below-half windows
-/

namespace Research

/-- The enlarged target step captures every factor of two of a number whose
2-adic order is at most `V`; hence its reduced modulus is odd. -/
theorem odd_reduced_modulus_of_twoAdicOrder_le_enlarged_target
    (m n V : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hV : twoAdicOrder m ≤ V) :
    Odd (m / m.gcd ((4 * n) * 2 ^ V)) := by
  have hp : 0 < (4 * n) * 2 ^ V := by positivity
  have horderP : V ≤ twoAdicOrder ((4 * n) * 2 ^ V) := by
    unfold twoAdicOrder
    rw [Nat.factorization_mul (by positivity : 4 * n ≠ 0)
      (by positivity : 2 ^ V ≠ 0), Finsupp.add_apply,
      Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul, factorization_two_at_two]
    omega
  exact odd_div_gcd_of_twoAdicOrder_le m ((4 * n) * 2 ^ V)
    hm hp (hV.trans horderP)

/-- Compatible conditions at the common center offset of the two reverse
windows. -/
def reverseWindowCenterConditions
    (n : ℕ → ℕ) (K H W A X p w : ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  (compatibleTwoWindowConditions n K H W A X p).filter fun u =>
    u.1.2 = w

/-- All compatible reverse-window conditions except the two center labels. -/
def reverseWindowOffCenterConditions
    (n : ℕ → ℕ) (K H W A X p w : ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  compatibleTwoWindowConditions n K H W A X p \
    reverseWindowCenterConditions n K H W A X p w

/-- A common divisor of two naturals divides their natural distance. -/
lemma dvd_natDist {g a b : ℕ} (ha : g ∣ a) (hb : g ∣ b) :
    g ∣ a.dist b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact Nat.dvd_sub hb ha
  · rw [Nat.dist_eq_sub_of_le_right hba]
    exact Nat.dvd_sub ha hb

/-- Away from the center of the shifted/root window, compatibility forces the
gcd below `scale*w`. -/
theorem reverseWindow_offCenter_large_is_left_center_incompatible
    (m n D w s X scale v : ℕ)
    (_hn : 0 < n) (hD : w < D) (hs : s < 2 * w + 1)
    (hX : D + X = n * (2 * v + 1))
    (hscale : 0 < scale)
    (hcomp : m.gcd (scale * n) ∣ D - w + s + X)
    (hoff : s ≠ w)
    (hlarge : scale * w < m.gcd (scale * n)) :
    False := by
  let g := m.gcd (scale * n)
  have hgStep : g ∣ scale * n := by
    dsimp [g]
    exact Nat.gcd_dvd_right _ _
  have hgScaleCenter : g ∣ scale * (D + X) := by
    rw [hX, show scale * (n * (2 * v + 1)) =
      (scale * n) * (2 * v + 1) by ring]
    exact dvd_mul_of_dvd_left hgStep _
  have hcomp' : g ∣ D - w + s + X := by simpa [g] using hcomp
  have hgScaleComp : g ∣ scale * (D - w + s + X) :=
    dvd_mul_of_dvd_right hcomp' scale
  have hdiff : (D - w + s + X).dist (D + X) = s.dist w := by
    rcases le_total s w with hsw | hws
    · rw [Nat.dist_eq_sub_of_le (by omega : D - w + s + X ≤ D + X),
        Nat.dist_eq_sub_of_le hsw]
      omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega : D + X ≤ D - w + s + X),
        Nat.dist_eq_sub_of_le_right hws]
      omega
  have hgScaleDist : g ∣ scale * (s.dist w) := by
    have hd := dvd_natDist hgScaleComp hgScaleCenter
    rw [Nat.dist_mul_left, hdiff] at hd
    exact hd
  have hdistPos : 0 < s.dist w := Nat.dist_pos_of_ne hoff
  have hgLe : g ≤ scale * (s.dist w) :=
    Nat.le_of_dvd (mul_pos hscale hdistPos) hgScaleDist
  have hdistLe : s.dist w ≤ w := by
    rcases le_total s w with hsw | hws
    · rw [Nat.dist_eq_sub_of_le hsw]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hws]
      omega
  have : g ≤ scale * w :=
    hgLe.trans (Nat.mul_le_mul_left scale hdistLe)
  dsimp [g] at this
  omega

/-- General side-aware version of the preceding geometry.  Every off-center
condition with gcd greater than `scale*w` is on the lower window and its lower
center is incompatible. -/
theorem reverseWindow_large_offCenter_data
    (m n D w s X scale v : ℕ)
    (hn : 0 < n) (hD : w < D) (hs : s < 2 * w + 1)
    (hroot : D + X = n * (2 * v + 1))
    (hscale : 0 < scale) (side : Bool)
    (hcomp : m.gcd (scale * n) ∣
      (if side then D - w + s + X else D - w + s))
    (hoff : s ≠ w)
    (hlarge : scale * w < m.gcd (scale * n)) :
    side = false ∧ ¬m.gcd (scale * n) ∣ D := by
  by_cases hside : side = true
  · subst side
    exfalso
    exact reverseWindow_offCenter_large_is_left_center_incompatible
      m n D w s X scale v hn hD hs hroot hscale hcomp hoff hlarge
  · have hsideFalse : side = false := Bool.eq_false_of_not_eq_true hside
    refine ⟨hsideFalse, ?_⟩
    intro hgD
    let g := m.gcd (scale * n)
    have hcomp' : g ∣ D - w + s := by
      simpa [g, hsideFalse] using hcomp
    have hgDist : g ∣ s.dist w := by
      have hEq : (D - w + s).dist D = s.dist w := by
        rcases le_total s w with hsw | hws
        · rw [Nat.dist_eq_sub_of_le (by omega : D - w + s ≤ D),
            Nat.dist_eq_sub_of_le hsw]
          omega
        · rw [Nat.dist_eq_sub_of_le_right (by omega : D ≤ D - w + s),
            Nat.dist_eq_sub_of_le_right hws]
          omega
      rw [← hEq]
      exact dvd_natDist hcomp' hgD
    have hgLe : g ≤ s.dist w :=
      Nat.le_of_dvd (Nat.dist_pos_of_ne hoff) hgDist
    have hdistLe : s.dist w ≤ w := by
      rcases le_total s w with hsw | hws
      · rw [Nat.dist_eq_sub_of_le hsw]; omega
      · rw [Nat.dist_eq_sub_of_le_right hws]; omega
    have : g ≤ w := hgLe.trans hdistLe
    dsimp [g] at this
    nlinarith

/-- A compatible noncentral lower offset has a very large reduced modulus.
The bound is uniform in the target odd quotient: if `n` dominates
`2*scale*B^2*w`, then the reduced modulus is greater than `B`. -/
theorem reverseWindow_left_incompatible_reduced_modulus_gt
    (m n D Q w s scale B : ℕ)
    (hn : 0 < n) (hm : n < m) (hD : w < D) (hQ : n = Q * D)
    (hs : s < 2 * w + 1) (hscale : 0 < scale)
    (hcomp : m.gcd (scale * n) ∣ D - w + s)
    (hincompat : ¬m.gcd (scale * n) ∣ D)
    (hsize : 2 * scale * B ^ 2 * w ≤ n) :
    B < m / m.gcd (scale * n) := by
  let g := m.gcd (scale * n)
  let q := m / g
  let E := D - w + s
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left (scale * n) (by omega)
  have hgM : g ∣ m := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hfac : m = g * q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' hgM).symm
  have hEpos : 0 < E := by dsimp [E]; omega
  have hcompE : g ∣ E := by simpa [g, E] using hcomp
  have hEle : E ≤ D + w := by dsimp [E]; omega
  have hgLtTwoD : g < 2 * D := by
    have hgE := Nat.le_of_dvd hEpos hcompE
    omega
  have hEneD : E ≠ D := by
    intro heq
    apply hincompat
    simpa [g, E, heq] using hcompE
  have hdistPos : 0 < E.dist D := Nat.dist_pos_of_ne hEneD
  have hdistLe : E.dist D ≤ w := by
    dsimp [E]
    rcases le_total s w with hsw | hws
    · rw [Nat.dist_eq_sub_of_le (by omega : D - w + s ≤ D)]
      omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega : D ≤ D - w + s)]
      omega
  have hgScaleN : g ∣ scale * n := by
    dsimp [g]
    exact Nat.gcd_dvd_right _ _
  have hQpos : 0 < Q := by
    rw [hQ] at hn
    exact Nat.pos_of_mul_pos_right hn
  have hgScaleQD : g ∣ scale * Q * D := by
    simpa [hQ, mul_assoc] using hgScaleN
  have hgScaleQE : g ∣ scale * Q * E := by
    simpa [mul_assoc] using
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hcompE Q) scale)
  have hgDist : g ∣ scale * Q * (E.dist D) := by
    rcases le_total E D with hED | hDE
    · rw [Nat.dist_eq_sub_of_le hED, Nat.mul_sub_left_distrib]
      exact Nat.dvd_sub hgScaleQD hgScaleQE
    · rw [Nat.dist_eq_sub_of_le_right hDE, Nat.mul_sub_left_distrib]
      exact Nat.dvd_sub hgScaleQE hgScaleQD
  have hgBound : g ≤ scale * Q * w := by
    have hle := Nat.le_of_dvd
      (mul_pos (mul_pos hscale hQpos) hdistPos) hgDist
    exact hle.trans (Nat.mul_le_mul_left (scale * Q) hdistLe)
  by_contra hnot
  have hqB : q ≤ B := by simpa [q, g] using Nat.not_lt.mp hnot
  have hQlt : Q < 2 * q := by
    have hmLt : m < 2 * D * q := by
      rw [hfac]
      exact Nat.mul_lt_mul_of_pos_right hgLtTwoD (by
        have hqpos : 0 < q := by
          dsimp [q, g]
          exact Nat.div_pos (Nat.gcd_le_left (scale * n) (by omega)) hgpos
        exact hqpos)
    rw [hQ] at hm
    nlinarith
  have hQle : Q ≤ 2 * B := by omega
  have hmBound : m ≤ 2 * scale * B ^ 2 * w := calc
    m = g * q := hfac
    _ ≤ (scale * Q * w) * B :=
      Nat.mul_le_mul hgBound hqB
    _ ≤ (scale * (2 * B) * w) * B := by
      exact Nat.mul_le_mul_right B
        (Nat.mul_le_mul_right w (Nat.mul_le_mul_left scale hQle))
    _ = 2 * scale * B ^ 2 * w := by ring
  omega

/-- A compatible lower reverse center has an odd nontrivial reduced modulus. -/
theorem reverse_left_center_reduced_odd_ge_three
    (m n D V : ℕ) (hm : n < m) (hn : 0 < n) (hDpos : 0 < D)
    (horder : twoAdicOrder m ≤ V)
    (hcomp : m.gcd ((4 * n) * 2 ^ V) ∣ D)
    (hDn : D < n) :
    Odd (m / m.gcd ((4 * n) * 2 ^ V)) ∧
      3 ≤ m / m.gcd ((4 * n) * 2 ^ V) := by
  let p := (4 * n) * 2 ^ V
  let g := m.gcd p
  let q := m / g
  have hodd : Odd q := by
    simpa [q, g, p] using
      odd_reduced_modulus_of_twoAdicOrder_le_enlarged_target
        m n V (by omega) hn horder
  have hgpos : 0 < g := by
    dsimp [g, p]
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hgM : g ∣ m := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hfac : m = g * q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' hgM).symm
  have hqne : q ≠ 1 := by
    intro hq
    have hgleD : g ≤ D := Nat.le_of_dvd hDpos (by simpa [g, p] using hcomp)
    rw [hfac, hq, mul_one] at hm
    omega
  refine ⟨by simpa [q, g, p] using hodd, ?_⟩
  obtain ⟨z, hz⟩ := hodd
  change 3 ≤ q
  have hqpos : 0 < q := by
    dsimp [q, g, p]
    exact Nat.div_pos (Nat.gcd_le_left _ (by omega)) hgpos
  omega

/-- A compatible shifted/root reverse center also has an odd nontrivial
reduced modulus.  Quotient one would divide both a power-of-two multiple of
`n` and an odd multiple of `n`, hence divide `n`. -/
theorem reverse_right_center_reduced_odd_ge_three
    (m n V v : ℕ) (hm : n < m) (hn : 0 < n)
    (horder : twoAdicOrder m ≤ V)
    (hcomp : m.gcd ((4 * n) * 2 ^ V) ∣ n * (2 * v + 1)) :
    Odd (m / m.gcd ((4 * n) * 2 ^ V)) ∧
      3 ≤ m / m.gcd ((4 * n) * 2 ^ V) := by
  let p := (4 * n) * 2 ^ V
  let g := m.gcd p
  let q := m / g
  have hodd : Odd q := by
    simpa [q, g, p] using
      odd_reduced_modulus_of_twoAdicOrder_le_enlarged_target
        m n V (by omega) hn horder
  have hgpos : 0 < g := by
    dsimp [g, p]
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hgM : g ∣ m := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hfac : m = g * q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' hgM).symm
  have hqne : q ≠ 1 := by
    intro hq
    have hgp : g ∣ n * 2 ^ (V + 2) := by
      have hg := Nat.gcd_dvd_right m p
      have hpEq : p = n * 2 ^ (V + 2) := by
        dsimp [p]
        rw [pow_succ, pow_succ]
        ring
      simpa [g, hpEq] using hg
    have hgo : g ∣ n * (2 * v + 1) := by simpa [g, p] using hcomp
    have hOdd : Odd (2 * v + 1) := ⟨v, by omega⟩
    have hgn : g ∣ n :=
      dvd_base_of_dvd_base_mul_twoPow_and_odd
        g n (V + 2) (2 * v + 1) hgp hgo hOdd
    rw [hfac, hq, mul_one] at hm
    exact (not_le_of_gt hm) (Nat.le_of_dvd hn hgn)
  refine ⟨by simpa [q, g, p] using hodd, ?_⟩
  obtain ⟨z, hz⟩ := hodd
  change 3 ≤ q
  have hqpos : 0 < q := by
    dsimp [q, g, p]
    exact Nat.div_pos (Nat.gcd_le_left _ (by omega)) hgpos
  omega

/-- Exact reduced affine form at a compatible lower reverse center. -/
theorem reverse_left_center_divisibility_iff_reduced
    (m n D Q V t : ℕ) (hm : 0 < m) (hnD : n = Q * D)
    (hcomp : m.gcd ((4 * n) * 2 ^ V) ∣ D) :
    m ∣ D + ((4 * n) * 2 ^ V) * t ↔
      m / m.gcd ((4 * n) * 2 ^ V) ∣
        1 + (4 * 2 ^ V * Q) * t := by
  let p := (4 * n) * 2 ^ V
  let g := m.gcd p
  let q := m / g
  let u := D / g
  have hgpos : 0 < g := by
    dsimp [g, p]
    exact Nat.gcd_pos_of_pos_left _ hm
  have hgm : m = g * q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' (by dsimp [g]; exact Nat.gcd_dvd_left _ _)).symm
  have hgD : g ∣ D := by simpa [g, p] using hcomp
  have hD : D = g * u := by
    dsimp [u]
    exact (Nat.mul_div_cancel' hgD).symm
  have hDp : D ∣ p := by
    dsimp [p]
    rw [hnD]
    exact ⟨4 * 2 ^ V * Q, by ring⟩
  have hcop : q.Coprime u := by
    dsimp [q, u, g, p]
    exact coprime_reduced_modulus_factor m ((4 * n) * 2 ^ V) D
      hm hcomp hDp
  change m ∣ D + p * t ↔ q ∣ 1 + (4 * 2 ^ V * Q) * t
  rw [hgm, hD]
  have hpForm : p = 4 * (Q * (g * u)) * 2 ^ V := by
    dsimp [p]
    rw [hnD, hD]
  rw [hpForm]
  rw [show g * u + (4 * (Q * (g * u)) * 2 ^ V) * t =
    g * (u * (1 + (4 * 2 ^ V * Q) * t)) by ring]
  exact mul_mul_dvd_mul_mul_iff_right g q u _ hgpos hcop

/-- Exact reduced affine form at the shifted/root reverse center. -/
theorem reverse_right_center_divisibility_iff_reduced
    (m n V v t : ℕ) (hm : 0 < m)
    (hcomp : m.gcd ((4 * n) * 2 ^ V) ∣ n * (2 * v + 1)) :
    m ∣ n * (2 * v + 1) + ((4 * n) * 2 ^ V) * t ↔
      m / m.gcd ((4 * n) * 2 ^ V) ∣
        (2 * v + 1) + (4 * 2 ^ V) * t := by
  let p := (4 * n) * 2 ^ V
  let g := m.gcd p
  let q := m / g
  have hgpos : 0 < g := by
    dsimp [g, p]
    exact Nat.gcd_pos_of_pos_left _ hm
  have hgm : m = g * q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' (by dsimp [g]; exact Nat.gcd_dvd_left _ _)).symm
  have hgp : g ∣ n * 2 ^ (V + 2) := by
    have hg := Nat.gcd_dvd_right m p
    have hpEq : p = n * 2 ^ (V + 2) := by
      dsimp [p]
      rw [pow_succ, pow_succ]
      ring
    simpa [g, hpEq] using hg
  have hgo : g ∣ n * (2 * v + 1) := by simpa [g, p] using hcomp
  have hOdd : Odd (2 * v + 1) := ⟨v, by omega⟩
  have hgn : g ∣ n :=
    dvd_base_of_dvd_base_mul_twoPow_and_odd
      g n (V + 2) (2 * v + 1) hgp hgo hOdd
  let u := n / g
  have hn : n = g * u := by
    dsimp [u]
    exact (Nat.mul_div_cancel' hgn).symm
  have hnp : n ∣ p := ⟨4 * 2 ^ V, by dsimp [p]; ring⟩
  have hcop : q.Coprime u := by
    dsimp [q, u, g, p]
    exact coprime_reduced_modulus_factor m ((4 * n) * 2 ^ V) n
      hm hgn hnp
  change m ∣ n * (2 * v + 1) + p * t ↔
    q ∣ (2 * v + 1) + (4 * 2 ^ V) * t
  rw [hgm, hn]
  have hpForm : p = 4 * (g * u) * 2 ^ V := by
    dsimp [p]
    rw [hn]
  rw [hpForm]
  rw [show g * u * (2 * v + 1) +
      (4 * (g * u) * 2 ^ V) * t =
    g * (u * ((2 * v + 1) + (4 * 2 ^ V) * t)) by ring]
  exact mul_mul_dvd_mul_mul_iff_right g q u _ hgpos hcop

end Research
/-!
# Side-aware polynomial protection for reverse-window center forms

The lower reverse-center slope contains the target quotient `Q`, while the
upper slope does not.  A canonical prime dividing `Q` can therefore protect
only upper-center conditions.  This file makes that harmless by activating the
lower form only at primes coprime to `Q`.
-/

namespace Research

open scoped BigOperators

/-- Local safe residues for the two reverse-center forms.  If the prime is not
coprime to the target quotient, the lower condition is inactive. -/
def reverseCenterSafeResidues
    (z Q scale root : ℕ) : Finset ℕ :=
  (Finset.range z).filter fun t =>
    (¬z ∣ root + scale * t) ∧
      (z.gcd Q = 1 → ¬z ∣ 1 + (scale * Q) * t)

/-- At least `z-2` residues survive at every canonical prime. -/
theorem sub_two_le_card_reverseCenterSafeResidues
    (z Q scale root : ℕ) (hz : 3 ≤ z)
    (hscale : z.gcd scale = 1) :
    z - 2 ≤ (reverseCenterSafeResidues z Q scale root).card := by
  by_cases hQ : z.gcd Q = 1
  · have hprod : z.gcd (scale * Q) = 1 := by
      exact (show z.Coprime scale from hscale).mul_right
        (show z.Coprime Q from hQ) |>.gcd_eq_one
    have heq : reverseCenterSafeResidues z Q scale root =
        affinePairSafeResidues z (scale * Q) 1 scale root := by
      ext t
      simp [reverseCenterSafeResidues, affinePairSafeResidues, hQ,
        and_comm]
    rw [heq]
    exact sub_two_le_card_affinePairSafeResidues
      z (scale * Q) 1 scale root hz hprod hscale
  · have heq : reverseCenterSafeResidues z Q scale root =
        affinePairSafeResidues z scale root scale root := by
      ext t
      simp [reverseCenterSafeResidues, affinePairSafeResidues, hQ,
        and_self]
    rw [heq]
    exact sub_two_le_card_affinePairSafeResidues
      z scale root scale root hz hscale hscale

/-- Simultaneous reverse-center-safe residues in one canonical-prime product
period. -/
def globalReverseCenterSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (Q scale root : ℕ) : Finset ℕ :=
  (Finset.range (∏ i, p i)).filter fun t =>
    ∀ i, t % p i ∈ reverseCenterSafeResidues (p i) Q scale root

/-- CRT injection from local reverse-center-safe residue sets. -/
theorem prod_card_reverseCenterSafeResidues_le_global
    {r : ℕ} (p : Fin r → ℕ) (Q scale root : ℕ)
    (hp : ∀ i, 0 < p i)
    (hpair : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    (∏ i, (reverseCenterSafeResidues (p i) Q scale root).card) ≤
      (globalReverseCenterSafeResidues p Q scale root).card := by
  classical
  let S : Finset (Fin r) := Finset.univ
  have hpne : ∀ i ∈ S, p i ≠ 0 := by
    intro i _
    exact Nat.ne_of_gt (hp i)
  have hpairS : Set.Pairwise S (fun i j => (p i).Coprime (p j)) := by
    intro i _ j _ hij
    exact hpair i j hij
  let α := ∀ i : Fin r,
    {x // x ∈ reverseCenterSafeResidues (p i) Q scale root}
  let crt (x : α) : ℕ :=
    Nat.chineseRemainderOfFinset (fun i => (x i : ℕ)) p S hpne hpairS
  have hcrt_lt (x : α) : crt x < ∏ i, p i := by
    have h := Nat.chineseRemainderOfFinset_lt_prod
      (fun i => (x i : ℕ)) p hpne hpairS
    simpa [crt, S] using h
  have hcrt_mod (x : α) (i : Fin r) : crt x % p i = (x i : ℕ) := by
    have hz : crt x ≡ (x i : ℕ) [MOD p i] :=
      (Nat.chineseRemainderOfFinset
        (fun j => (x j : ℕ)) p S hpne hpairS).property i (by simp [S])
    have hxlt : (x i : ℕ) < p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp (x i).property).1
    rw [Nat.ModEq] at hz
    simpa [Nat.mod_eq_of_lt hxlt] using hz
  let f : α → {t // t ∈ globalReverseCenterSafeResidues p Q scale root} :=
    fun x => ⟨crt x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hcrt_lt x), fun i => by
        rw [hcrt_mod x i]
        exact (x i).property⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    funext i
    apply Subtype.ext
    have hcrt : crt x = crt y := congrArg Subtype.val hxy
    have hx := hcrt_mod x i
    have hy := hcrt_mod y i
    calc
      (x i : ℕ) = crt x % p i := hx.symm
      _ = crt y % p i := by rw [hcrt]
      _ = (y i : ℕ) := hy
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [α, Fintype.card_pi, card_fib_member] using hcard

/-- Polynomial product density for the side-aware global safe set. -/
theorem prod_sub_two_le_globalReverseCenterSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (Q scale root : ℕ)
    (hp3 : ∀ i, 3 ≤ p i)
    (hscale : ∀ i, (p i).gcd scale = 1)
    (hpair : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    (∏ i, (p i - 2)) ≤
      (globalReverseCenterSafeResidues p Q scale root).card := by
  calc
    (∏ i, (p i - 2)) ≤
        ∏ i, (reverseCenterSafeResidues (p i) Q scale root).card := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Nat.zero_le _
      · intro i hi
        exact sub_two_le_card_reverseCenterSafeResidues
          (p i) Q scale root (hp3 i) (hscale i)
    _ ≤ (globalReverseCenterSafeResidues p Q scale root).card :=
      prod_card_reverseCenterSafeResidues_le_global p Q scale root
        (fun i => by have := hp3 i; omega) hpair

/-- Enumerate an unordered canonical-prime family and retain polynomially many
side-aware reverse-center-safe residues. -/
theorem exists_prime_enumeration_with_reverseCenter_safe_bound_onto
    (S : Finset ℕ) (Q scale root : ℕ)
    (hprime : ∀ z ∈ S, z.Prime)
    (hodd : ∀ z ∈ S, Odd z)
    (hscale : ∀ z ∈ S, z.gcd scale = 1) :
    ∃ p : Fin S.card → ℕ,
      (∏ i, p i) = ∏ z ∈ S, z ∧
      (∀ i, 3 ≤ p i) ∧
      (∀ i j, i ≠ j → (p i).Coprime (p j)) ∧
      (∀ z ∈ S, ∃ i, p i = z) ∧
      2 * (∏ i, p i) ≤
        (S.card + 1) * (S.card + 2) *
          (globalReverseCenterSafeResidues p Q scale root).card := by
  classical
  let e : Fin S.card ≃ {x // x ∈ S} :=
    (Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans
      (Fintype.equivFin {x // x ∈ S}).symm
  let p : Fin S.card → ℕ := fun i => (e i : ℕ)
  have hpMem (i : Fin S.card) : p i ∈ S := (e i).property
  have hpPrime (i : Fin S.card) : (p i).Prime :=
    hprime (p i) (hpMem i)
  have hpOdd (i : Fin S.card) : Odd (p i) := hodd (p i) (hpMem i)
  have hp3 (i : Fin S.card) : 3 ≤ p i := by
    have h2 := (hpPrime i).two_le
    have hne : p i ≠ 2 := by
      intro heq
      have heven : Even (p i) := by rw [heq]; norm_num
      exact (Nat.not_even_iff_odd.mpr (hpOdd i)) heven
    omega
  have hpPair : ∀ i j, i ≠ j → (p i).Coprime (p j) := by
    intro i j hij
    apply (Nat.coprime_primes (hpPrime i) (hpPrime j)).mpr
    intro hpij
    apply hij
    exact e.injective (Subtype.ext hpij)
  have hprod : (∏ i, p i) = ∏ z ∈ S, z := by
    calc
      (∏ i, p i) = ∏ x : {x // x ∈ S}, (x : ℕ) :=
        Equiv.prod_comp e (fun x : {x // x ∈ S} => (x : ℕ))
      _ = ∏ z ∈ S, z := Finset.prod_coe_sort S (fun z => z)
  have hprodSub : (∏ i, (p i - 2)) = ∏ z ∈ S, (z - 2) := by
    calc
      (∏ i, (p i - 2)) =
          ∏ x : {x // x ∈ S}, ((x : ℕ) - 2) :=
        Equiv.prod_comp e (fun x : {x // x ∈ S} => ((x : ℕ) - 2))
      _ = ∏ z ∈ S, (z - 2) :=
        Finset.prod_coe_sort S (fun z => z - 2)
  have hsafe : (∏ i, (p i - 2)) ≤
      (globalReverseCenterSafeResidues p Q scale root).card :=
    prod_sub_two_le_globalReverseCenterSafeResidues p Q scale root hp3
      (fun i => hscale (p i) (hpMem i)) hpPair
  have honto : ∀ z ∈ S, ∃ i, p i = z := by
    intro z hz
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hS3 : ∀ z ∈ S, 3 ≤ z := by
    intro z hz
    have h2 := (hprime z hz).two_le
    have hne : z ≠ 2 := by
      intro heq
      have heven : Even z := by rw [heq]; norm_num
      exact (Nat.not_even_iff_odd.mpr (hodd z hz)) heven
    omega
  have hdensity := two_mul_prod_le_card_factor_mul_prod_sub_two S hS3
  refine ⟨p, hprod, hp3, hpPair, honto, ?_⟩
  calc
    2 * (∏ i, p i) = 2 * (∏ z ∈ S, z) := by rw [hprod]
    _ ≤ (S.card + 1) * (S.card + 2) *
        (∏ z ∈ S, (z - 2)) := hdensity
    _ = (S.card + 1) * (S.card + 2) *
        (∏ i, (p i - 2)) := by rw [hprodSub]
    _ ≤ (S.card + 1) * (S.card + 2) *
        (globalReverseCenterSafeResidues p Q scale root).card :=
      Nat.mul_le_mul_left _ hsafe

/-- Replicate one complete side-aware safe period. -/
def replicatedGlobalReverseCenterSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (Q scale root T : ℕ) : Finset ℕ :=
  ((Finset.range T).product
    (globalReverseCenterSafeResidues p Q scale root)).image fun z =>
      z.2 + (∏ i, p i) * z.1

lemma card_replicatedGlobalReverseCenterSafeResidues
    {r : ℕ} (p : Fin r → ℕ) (Q scale root T : ℕ)
    (hM : 0 < ∏ i, p i) :
    (replicatedGlobalReverseCenterSafeResidues p Q scale root T).card =
      T * (globalReverseCenterSafeResidues p Q scale root).card := by
  classical
  unfold replicatedGlobalReverseCenterSafeResidues
  rw [Finset.card_image_of_injOn]
  · simp
  · intro z hz w hw hzw
    have hzlt : z.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hz).2).1
    have hwlt : w.2 < ∏ i, p i :=
      Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp hw).2).1
    have hrem := congrArg (fun x => x % (∏ i, p i)) hzw
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzlt,
      Nat.mod_eq_of_lt hwlt] at hrem
    have hblock : z.1 = w.1 := by
      change z.2 + (∏ i, p i) * z.1 =
        w.2 + (∏ i, p i) * w.1 at hzw
      rw [hrem] at hzw
      exact Nat.mul_left_cancel hM (Nat.add_left_cancel hzw)
    cases z
    cases w
    simp_all

/-- Complete scaled side-aware center protection.  Lower center moduli must be
coprime to the target quotient; upper moduli need not be. -/
theorem exists_exact_period_with_scaled_polynomially_many_reverse_centers
    {ι : Type*} [DecidableEq ι]
    (Qmods : Finset ℕ) (C : Finset ι) (side : ι → Bool)
    (offset qmod : ι → ℕ) (step targetQ scale root : ℕ)
    (hQ3 : ∀ q ∈ Qmods, 3 ≤ q)
    (hQodd : ∀ q ∈ Qmods, Odd q)
    (hQscale : ∀ q ∈ Qmods, q.gcd scale = 1)
    (hcover : ∀ u ∈ C, ∃ q ∈ Qmods,
      (side u = false → q.gcd targetQ = 1) ∧
      ∀ t, qmod u ∣ offset u + step * t →
        if side u then q ∣ root + scale * t
        else q ∣ 1 + (scale * targetQ) * t) :
    let S := centerPrimeFactors Qmods
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C offset qmod step (T * M)).card := by
  classical
  let S := centerPrimeFactors Qmods
  have hSdata := centerPrimeFactors_prime_odd_ge_three Qmods hQ3 hQodd
  have hSprime : ∀ z ∈ S, z.Prime := fun z hz => (hSdata z hz).1
  have hSodd : ∀ z ∈ S, Odd z := fun z hz => (hSdata z hz).2.1
  have hSscale : ∀ z ∈ S, z.gcd scale = 1 := by
    intro z hz
    obtain ⟨q, hqQ, hqz⟩ := (mem_centerPrimeFactors_iff Qmods z).mp hz
    have hzd : z ∣ q := by simpa [hqz] using Nat.minFac_dvd q
    exact (Nat.Coprime.of_dvd_left hzd (hQscale q hqQ)).gcd_eq_one
  obtain ⟨p, hprod, hp3, hpPair, honto, hsafeBound⟩ :=
    exists_prime_enumeration_with_reverseCenter_safe_bound_onto
      S targetQ scale root hSprime hSodd hSscale
  let M := ∏ i, p i
  have hMpos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact lt_of_lt_of_le (by norm_num) (hp3 i)
  refine ⟨M, hMpos, hprod, ?_⟩
  intro T
  have hsubset :
      replicatedGlobalReverseCenterSafeResidues p targetQ scale root T ⊆
        protectedCandidates C offset qmod step (T * M) := by
    intro t htRep
    obtain ⟨z, hzProd, rfl⟩ := Finset.mem_image.mp htRep
    have hzT := Finset.mem_range.mp (Finset.mem_product.mp hzProd).1
    have hzSafe := (Finset.mem_product.mp hzProd).2
    have hzData := Finset.mem_filter.mp hzSafe
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hzlt := Finset.mem_range.mp hzData.1
      dsimp [M]
      nlinarith
    · intro u huC hbad
      obtain ⟨q, hqQ, hlowCop, himp⟩ := hcover u huC
      have hform := himp (z.2 + M * z.1) hbad
      have hqne : q ≠ 1 := by have := hQ3 q hqQ; omega
      let prime := q.minFac
      have hprimeS : prime ∈ S :=
        (mem_centerPrimeFactors_iff Qmods prime).mpr ⟨q, hqQ, rfl⟩
      obtain ⟨i, hpi⟩ := honto prime hprimeS
      have hsafeI := Finset.mem_filter.mp (hzData.2 i)
      have hpM : p i ∣ M := by
        dsimp [M]
        exact Finset.dvd_prod_of_mem p (by simp)
      have hprimeDvd : prime ∣ q := Nat.minFac_dvd q
      by_cases hside : side u = true
      · have hform' : q ∣ root + scale * (z.2 + M * z.1) := by
          simpa [hside] using hform
        have hpbad : p i ∣ root + scale * z.2 := by
          have hd : p i ∣ root + scale * (z.2 + M * z.1) := by
            simpa [hpi] using dvd_trans hprimeDvd hform'
          rw [show root + scale * (z.2 + M * z.1) =
            scale * M * z.1 + (root + scale * z.2) by ring] at hd
          have htail : p i ∣ scale * M * z.1 :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM scale) z.1
          exact (Nat.dvd_add_iff_right htail).mpr hd
        apply hsafeI.2.1
        have hzmod : z.2 ≡ z.2 % p i [MOD p i] :=
          (Nat.mod_modEq z.2 (p i)).symm
        have hlin : root + scale * z.2 ≡
            root + scale * (z.2 % p i) [MOD p i] :=
          (Nat.ModEq.refl root).add (hzmod.mul_left scale)
        exact (hlin.dvd_iff dvd_rfl).mp hpbad
      · have hsideFalse : side u = false := Bool.eq_false_of_not_eq_true hside
        have hqCop : q.gcd targetQ = 1 := hlowCop hsideFalse
        have hpCop : (p i).gcd targetQ = 1 := by
          have hpq : p i ∣ q := by simpa [hpi] using hprimeDvd
          exact (Nat.Coprime.of_dvd_left hpq hqCop).gcd_eq_one
        have hform' : q ∣ 1 + (scale * targetQ) *
            (z.2 + M * z.1) := by simpa [hsideFalse] using hform
        have hpbad : p i ∣ 1 + (scale * targetQ) * z.2 := by
          have hd : p i ∣ 1 + (scale * targetQ) *
              (z.2 + M * z.1) := by
            simpa [hpi] using dvd_trans hprimeDvd hform'
          rw [show 1 + (scale * targetQ) * (z.2 + M * z.1) =
            (scale * targetQ) * M * z.1 +
              (1 + (scale * targetQ) * z.2) by ring] at hd
          have htail : p i ∣ (scale * targetQ) * M * z.1 :=
            dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hpM (scale * targetQ)) z.1
          exact (Nat.dvd_add_iff_right htail).mpr hd
        apply hsafeI.2.2 hpCop
        have hzmod : z.2 ≡ z.2 % p i [MOD p i] :=
          (Nat.mod_modEq z.2 (p i)).symm
        have hlin : 1 + (scale * targetQ) * z.2 ≡
            1 + (scale * targetQ) * (z.2 % p i) [MOD p i] :=
          (Nat.ModEq.refl 1).add (hzmod.mul_left (scale * targetQ))
        exact (hlin.dvd_iff dvd_rfl).mp hpbad
  have hcard := Finset.card_le_card hsubset
  have hrepCard := card_replicatedGlobalReverseCenterSafeResidues
    p targetQ scale root T hMpos
  have hbaseScaled := Nat.mul_le_mul_left T hsafeBound
  calc
    2 * (T * M) = T * (2 * (∏ i, p i)) := by dsimp [M]; ring
    _ ≤ T * ((S.card + 1) * (S.card + 2) *
        (globalReverseCenterSafeResidues p targetQ scale root).card) :=
      hbaseScaled
    _ = (S.card + 1) * (S.card + 2) *
        (replicatedGlobalReverseCenterSafeResidues
          p targetQ scale root T).card := by
      rw [hrepCard]
      ring
    _ ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C offset qmod step (T * M)).card :=
      Nat.mul_le_mul_left _ hcard

end Research
/-!
# Polynomially many protected candidates for actual reverse-window centers
-/

namespace Research

open scoped BigOperators

/-- Reduced moduli represented by the compatible reverse-window centers. -/
def reverseWindowCenterReducedModuli
    (n : ℕ → ℕ) (K H W A X p w : ℕ) : Finset ℕ :=
  (reverseWindowCenterConditions n K H W A X p w).image fun u =>
    twoWindowModulus n u / (twoWindowModulus n u).gcd p

/-- The actual lower/root reverse centers retain polynomially many protected
candidates for the enlarged step `(4n_K)2^V`. -/
theorem exists_exact_scaled_polynomially_many_reverseWindow_center_candidates
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K G w D Q X V v : ℕ) (_hKG : K < G)
    (hD : w < D) (hDn : D < n K) (hQ : n K = Q * D)
    (hX : D + X = n K * (2 * v + 1))
    (horder : ∀ j, K < j → j < G → twoAdicOrder (n j) ≤ V) :
    let W := 2 * w + 1
    let A := D - w
    let p := (4 * n K) * 2 ^ V
    let C := reverseWindowCenterConditions n K G W A X p w
    let Qmods := reverseWindowCenterReducedModuli n K G W A X p w
    let S := centerPrimeFactors Qmods
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p (T * M)).card := by
  classical
  let W := 2 * w + 1
  let A := D - w
  let p := (4 * n K) * 2 ^ V
  let scale := 4 * 2 ^ V
  let C := reverseWindowCenterConditions n K G W A X p w
  let Qmods := reverseWindowCenterReducedModuli n K G W A X p w
  have hcenterLow : A + w = D := by dsimp [A]; omega
  have hcenterHigh : A + w + X = n K * (2 * v + 1) := by
    rw [hcenterLow]
    exact hX
  have hQdata : ∀ q ∈ Qmods, Odd q ∧ 3 ≤ q := by
    intro q hqQ
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hqQ
    have huCompat := (Finset.mem_filter.mp huC).1
    have huCenter := (Finset.mem_filter.mp huC).2
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huComp := (Finset.mem_filter.mp huCompat).2
    have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
    have hjData := Finset.mem_filter.mp huPair.1
    have hjG := Finset.mem_range.mp hjData.1
    have hKj := hjData.2
    have hm : n K < n u.1.1 := hmono hKj
    have hord := horder u.1.1 hKj hjG
    by_cases hside : u.2 = true
    · have hcompHigh : (n u.1.1).gcd p ∣ n K * (2 * v + 1) := by
        simpa [twoWindowModulus, twoWindowOffset, hside, huCenter,
          p, A, hcenterHigh] using huComp
      simpa [twoWindowModulus, p] using
        reverse_right_center_reduced_odd_ge_three
          (n u.1.1) (n K) V v hm (hpos K) hord
            (by simpa [p] using hcompHigh)
    · have hsideFalse : u.2 = false := Bool.eq_false_of_not_eq_true hside
      have hcompLow : (n u.1.1).gcd p ∣ D := by
        simpa [twoWindowModulus, twoWindowOffset, hsideFalse, huCenter,
          p, A, hcenterLow] using huComp
      simpa [twoWindowModulus, p] using
        reverse_left_center_reduced_odd_ge_three
          (n u.1.1) (n K) D V hm (hpos K) (by omega) hord
            (by simpa [p] using hcompLow) hDn
  have hQscale : ∀ q ∈ Qmods, q.gcd scale = 1 := by
    intro q hqQ
    have hodd := (hQdata q hqQ).1
    have hc : q.Coprime (2 ^ (V + 2)) :=
      (Nat.coprime_two_right.mpr hodd).pow_right (V + 2)
    have hscaleEq : scale = 2 ^ (V + 2) := by
      dsimp [scale]
      rw [pow_succ, pow_succ]
      ring
    rw [hscaleEq]
    exact hc.gcd_eq_one
  apply exists_exact_period_with_scaled_polynomially_many_reverse_centers
    Qmods C (fun u => u.2) (twoWindowOffset A X)
      (twoWindowModulus n) p Q scale (2 * v + 1)
  · exact fun q hq => (hQdata q hq).2
  · exact fun q hq => (hQdata q hq).1
  · exact hQscale
  · intro u huC
    have huCompat := (Finset.mem_filter.mp huC).1
    have huCenter := (Finset.mem_filter.mp huC).2
    have huComp := (Finset.mem_filter.mp huCompat).2
    let m := n u.1.1
    let g := m.gcd p
    let q := m / g
    refine ⟨q, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u, huC, rfl⟩
    · intro hsideFalse
      have hcompLow : g ∣ D := by
        simpa [g, m, twoWindowModulus, twoWindowOffset, hsideFalse,
          huCenter, A, hcenterLow] using huComp
      have hgpos : 0 < g := by
        dsimp [g, m, p]
        exact Nat.gcd_pos_of_pos_left _ (hpos u.1.1)
      have hcopFull : q.Coprime (p / g) := by
        dsimp [q, g, m]
        exact Nat.coprime_div_gcd_div_gcd hgpos
      have hgQp : g * Q ∣ p := by
        obtain ⟨z, hz⟩ := hcompLow
        refine ⟨scale * z, ?_⟩
        dsimp [p, scale] at *
        rw [hQ, hz]
        ring
      have hQdiv : Q ∣ p / g := by
        apply (Nat.dvd_div_iff_mul_dvd (by dsimp [g]; exact Nat.gcd_dvd_right _ _)).mpr
        simpa [mul_comm] using hgQp
      exact (hcopFull.of_dvd_right hQdiv).gcd_eq_one
    · intro t hbad
      by_cases hside : u.2 = true
      · have hcompHigh : g ∣ n K * (2 * v + 1) := by
          simpa [g, m, twoWindowModulus, twoWindowOffset, hside,
            huCenter, A, hcenterHigh] using huComp
        simp only [hside, ite_true]
        apply (reverse_right_center_divisibility_iff_reduced
          m (n K) V v t (hpos u.1.1)
            (by simpa [g, m, p] using hcompHigh)).mp
        simpa [m, p, twoWindowModulus, twoWindowOffset, hside,
          huCenter, A, hcenterHigh] using hbad
      · have hsideFalse : u.2 = false := Bool.eq_false_of_not_eq_true hside
        have hcompLow : g ∣ D := by
          simpa [g, m, twoWindowModulus, twoWindowOffset, hsideFalse,
            huCenter, A, hcenterLow] using huComp
        simp only [hsideFalse, Bool.false_eq_true, ↓reduceIte]
        apply (reverse_left_center_divisibility_iff_reduced
          m (n K) D Q V t (hpos u.1.1) hQ
            (by simpa [g, m, p] using hcompLow)).mp
        simpa [m, p, twoWindowModulus, twoWindowOffset, hsideFalse,
          huCenter, A, hcenterLow] using hbad

end Research
/-!
# Weighted budgets for sparse high-gcd compatible conditions
-/

namespace Research

open scoped BigOperators

/-- On any family of compatible conditions with gcd larger than the window,
position and side determine the unique compatible offset. -/
theorem positionSide_injective_on_sparse_highGcd
    (n : ℕ → ℕ) (K H W A X p : ℕ) (S : Finset ((ℕ × ℕ) × Bool))
    (hsub : S ⊆ compatibleTwoWindowConditions n K H W A X p)
    (hhigh : ∀ u ∈ S, W < (n u.1.1).gcd p) :
    Set.InjOn (fun u : ((ℕ × ℕ) × Bool) => (u.1.1, u.2)) S := by
  intro u hu v hv huv
  have huComp := hsub hu
  have hvComp := hsub hv
  have huBase := (Finset.mem_filter.mp huComp).1
  have hvBase := (Finset.mem_filter.mp hvComp).1
  have huSol := (Finset.mem_filter.mp huComp).2
  have hvSol := (Finset.mem_filter.mp hvComp).2
  have hsu : u.1.2 < W :=
    Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_product.mp huBase).1).2
  have hsv : v.1.2 < W :=
    Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_product.mp hvBase).1).2
  have hju : u.1.1 = v.1.1 :=
    congrArg (fun z : ℕ × Bool => z.1) huv
  have hbu : u.2 = v.2 :=
    congrArg (fun z : ℕ × Bool => z.2) huv
  let g := (n u.1.1).gcd p
  have hgW : W < g := by simpa [g] using hhigh u hu
  have huD : g ∣ A + u.1.2 + (if u.2 = true then X else 0) := by
    simpa [g, twoWindowModulus, twoWindowOffset] using huSol
  have hvD : g ∣ A + v.1.2 + (if u.2 = true then X else 0) := by
    simpa [g, twoWindowModulus, twoWindowOffset, hju, hbu] using hvSol
  have hsEq : u.1.2 = v.1.2 := by
    rcases le_total u.1.2 v.1.2 with hle | hle
    · have hd : g ∣ v.1.2 - u.1.2 := by
        have heq :
            (A + v.1.2 + (if u.2 = true then X else 0)) -
              (A + u.1.2 + (if u.2 = true then X else 0)) =
                v.1.2 - u.1.2 := by omega
        rw [← heq]
        exact Nat.dvd_sub hvD huD
      have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : g ∣ u.1.2 - v.1.2 := by
        have heq :
            (A + u.1.2 + (if u.2 = true then X else 0)) -
              (A + v.1.2 + (if u.2 = true then X else 0)) =
                u.1.2 - v.1.2 := by omega
        rw [← heq]
        exact Nat.dvd_sub huD hvD
      have hz := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  rcases u with ⟨⟨uj, us⟩, ub⟩
  rcases v with ⟨⟨vj, vs⟩, vb⟩
  simp only at hju hbu hsEq
  subst vj
  subst vs
  subst vb
  rfl

/-- A sparse high-gcd family whose gcds are at most `Z` has weighted budget at
most two copies of `RZ/n_j+1`, one per side. -/
theorem sparse_highGcd_budget_cast_le_of_gcd_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K H W A X p R Z : ℕ) (S : Finset ((ℕ × ℕ) × Bool))
    (hsub : S ⊆ compatibleTwoWindowConditions n K H W A X p)
    (hhigh : ∀ u ∈ S, W < (n u.1.1).gcd p)
    (hle : ∀ u ∈ S, (n u.1.1).gcd p ≤ Z) :
    ((∑ u ∈ S, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) := by
  classical
  let f : ((ℕ × ℕ) × Bool) → ℕ × Bool := fun u => (u.1.1, u.2)
  let T := (laterPositionRange K H).product (Finset.univ : Finset Bool)
  let upper : ℕ × Bool → ℝ := fun y => (R : ℝ) * Z / n y.1 + 1
  have hmap : S.image f ⊆ T := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have huBase := (Finset.mem_filter.mp (hsub hu)).1
    have hj := (Finset.mem_product.mp (Finset.mem_product.mp huBase).1).1
    exact Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
  have hinj := positionSide_injective_on_sparse_highGcd
    n K H W A X p S hsub hhigh
  have hpoint : ∀ u ∈ S,
      (((R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1 : ℕ) : ℝ)) ≤ upper (f u) := by
    intro u hu
    let m := n u.1.1
    let g := m.gcd p
    have hm : 0 < m := hpos u.1.1
    have hdiv := div_div_gcd_eq_mul_div R m p hm
    have hcast : (((R * g) / m : ℕ) : ℝ) ≤ (R : ℝ) * g / m := by
      have hc : (((R * g) / m : ℕ) : ℝ) ≤ ((R * g : ℕ) : ℝ) / m :=
        Nat.cast_div_le
      push_cast at hc
      exact hc
    have hgZreal : (g : ℝ) ≤ Z := by exact_mod_cast hle u hu
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have hmain : (((R / (m / g) + 1 : ℕ) : ℝ)) ≤
        (R : ℝ) * Z / m + 1 := by
      push_cast
      rw [show R / (m / g) = (R * g) / m by
        simpa [g] using hdiv]
      calc
        (((R * g) / m : ℕ) : ℝ) + 1 ≤ (R : ℝ) * g / m + 1 := by
          linarith
        _ ≤ (R : ℝ) * Z / m + 1 := by
          gcongr
    simpa [upper, f, m, g, twoWindowModulus] using hmain
  calc
    ((∑ u ∈ S, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) =
        ∑ u ∈ S, (((R / (twoWindowModulus n u /
          (twoWindowModulus n u).gcd p) + 1 : ℕ) : ℝ)) := by push_cast; rfl
    _ ≤ ∑ u ∈ S, upper (f u) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hpoint u hu
    _ = ∑ y ∈ S.image f, upper y := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ y ∈ T, upper y :=
      Finset.sum_le_sum_of_subset_of_nonneg hmap (by
        intro y hyT hyS
        dsimp [upper]
        positivity)
    _ = 2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) := by
      simp [T, upper, Finset.sum_product]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- If every reduced modulus in a sparse family is greater than `B>0`, its
budget is at most two conditions per position times `R/B+1`. -/
theorem sparse_highGcd_budget_cast_le_of_reduced_gt
    (n : ℕ → ℕ) (_hpos : ∀ k, 0 < n k)
    (K H W A X p R B : ℕ) (S : Finset ((ℕ × ℕ) × Bool))
    (hB : 0 < B)
    (hsub : S ⊆ compatibleTwoWindowConditions n K H W A X p)
    (hhigh : ∀ u ∈ S, W < (n u.1.1).gcd p)
    (hred : ∀ u ∈ S, B < n u.1.1 / (n u.1.1).gcd p) :
    ((∑ u ∈ S, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) := by
  classical
  let f : ((ℕ × ℕ) × Bool) → ℕ × Bool := fun u => (u.1.1, u.2)
  let T := (laterPositionRange K H).product (Finset.univ : Finset Bool)
  have hmap : S.image f ⊆ T := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have huBase := (Finset.mem_filter.mp (hsub hu)).1
    have hj := (Finset.mem_product.mp (Finset.mem_product.mp huBase).1).1
    exact Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
  have hinj := positionSide_injective_on_sparse_highGcd
    n K H W A X p S hsub hhigh
  have hpoint : ∀ u ∈ S,
      (((R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1 : ℕ) : ℝ)) ≤
        (R : ℝ) / B + 1 := by
    intro u hu
    let q := n u.1.1 / (n u.1.1).gcd p
    have hq : B < q := by simpa [q] using hred u hu
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le hB hq.le)
    have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
    have hc : (((R / q : ℕ) : ℝ)) ≤ (R : ℝ) / q := Nat.cast_div_le
    have hmain : (((R / q + 1 : ℕ) : ℝ)) ≤ (R : ℝ) / B + 1 := by
      push_cast
      calc
        (((R / q : ℕ) : ℝ)) + 1 ≤ (R : ℝ) / q + 1 := by linarith
        _ ≤ (R : ℝ) / B + 1 := by
          have hdivle : (R : ℝ) / q ≤ (R : ℝ) / B :=
            div_le_div_of_nonneg_left (by positivity) hBreal
              (by exact_mod_cast hq.le)
          linarith
    simpa [q, twoWindowModulus] using hmain
  have hcard : S.card ≤ 2 * (laterPositionRange K H).card := by
    calc
      S.card = (S.image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ T.card := Finset.card_le_card hmap
      _ = 2 * (laterPositionRange K H).card := by simp [T, Nat.mul_comm]
  calc
    ((∑ u ∈ S, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) =
        ∑ u ∈ S, (((R / (twoWindowModulus n u /
          (twoWindowModulus n u).gcd p) + 1 : ℕ) : ℝ)) := by push_cast; rfl
    _ ≤ ∑ _u ∈ S, ((R : ℝ) / B + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hpoint u hu
    _ = S.card * ((R : ℝ) / B + 1) := by simp; ring
    _ ≤ (2 * (laterPositionRange K H).card) * ((R : ℝ) / B + 1) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · positivity
    _ = 2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) := by ring

end Research
/-!
# Complete reverse-window off-center budget
-/

namespace Research

open scoped BigOperators

/-- Low, intermediate, and exceptional pieces of the reverse off-center family. -/
def reverseWindowLowOffCenterConditions
    (n : ℕ → ℕ) (K H W A X p w : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (reverseWindowOffCenterConditions n K H W A X p w).filter fun u =>
    (n u.1.1).gcd p ≤ W

def reverseWindowMidOffCenterConditions
    (n : ℕ → ℕ) (K H W A X p w Z : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (reverseWindowOffCenterConditions n K H W A X p w).filter fun u =>
    W < (n u.1.1).gcd p ∧ (n u.1.1).gcd p ≤ Z

def reverseWindowExceptionalConditions
    (n : ℕ → ℕ) (K H W A X p w Z : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (reverseWindowOffCenterConditions n K H W A X p w).filter fun u =>
    Z < (n u.1.1).gcd p

/-- The three displayed pieces cover every reverse off-center condition when
`W≤Z`. -/
theorem reverseWindow_offCenter_subset_three_parts
    (n : ℕ → ℕ) (K H W A X p w Z : ℕ) :
    reverseWindowOffCenterConditions n K H W A X p w ⊆
      reverseWindowLowOffCenterConditions n K H W A X p w ∪
        reverseWindowMidOffCenterConditions n K H W A X p w Z ∪
          reverseWindowExceptionalConditions n K H W A X p w Z := by
  intro u hu
  simp only [reverseWindowLowOffCenterConditions,
    reverseWindowMidOffCenterConditions, reverseWindowExceptionalConditions,
    Finset.mem_union, Finset.mem_filter]
  by_cases hlo : (n u.1.1).gcd p ≤ W
  · exact Or.inl (Or.inl ⟨hu, hlo⟩)
  · by_cases hmid : (n u.1.1).gcd p ≤ Z
    · exact Or.inl (Or.inr ⟨hu, Nat.lt_of_not_ge hlo, hmid⟩)
    · exact Or.inr ⟨hu, Nat.lt_of_not_ge hmid⟩

/-- Complete finite reverse-window budget.  Ordinary low gcds retain the
linear F-163 bound; intermediate gcds are sparse and bounded by `scale*w`;
all remaining conditions have reduced modulus greater than `B`. -/
theorem reverseWindow_offCenter_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K H w D Q X V v R B : ℕ)
    (_hKH : K < H) (hw : 0 < w) (hD : w < D) (hB : 0 < B)
    (hQ : n K = Q * D) (hX : D + X = n K * (2 * v + 1))
    (hsize : 2 * (4 * 2 ^ V) * B ^ 2 * w ≤ n K) :
    let W := 2 * w + 1
    let A := D - w
    let p := (4 * n K) * 2 ^ V
    let Z := (4 * 2 ^ V) * w
    let O := reverseWindowOffCenterConditions n K H W A X p w
    ((∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      (4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card) +
      2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) +
      2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) := by
  classical
  let W := 2 * w + 1
  let A := D - w
  let p := (4 * n K) * 2 ^ V
  let scale := 4 * 2 ^ V
  let Z := scale * w
  let O := reverseWindowOffCenterConditions n K H W A X p w
  let Low := reverseWindowLowOffCenterConditions n K H W A X p w
  let Mid := reverseWindowMidOffCenterConditions n K H W A X p w Z
  let Exc := reverseWindowExceptionalConditions n K H W A X p w Z
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hWZ : W ≤ Z := by
    dsimp [W, Z, scale]
    have hpow : 0 < 2 ^ V := pow_pos (by norm_num) V
    nlinarith
  have hcover : O ⊆ Low ∪ Mid ∪ Exc :=
    reverseWindow_offCenter_subset_three_parts
      n K H W A X p w Z
  let cost : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1
  have hsplitNat : (∑ u ∈ O, cost u) ≤
      (∑ u ∈ Low, cost u) + (∑ u ∈ Mid, cost u) +
        ∑ u ∈ Exc, cost u := by
    calc
      (∑ u ∈ O, cost u) ≤ ∑ u ∈ Low ∪ Mid ∪ Exc, cost u :=
        Finset.sum_le_sum_of_subset hcover
      _ ≤ (∑ u ∈ Low, cost u) + (∑ u ∈ Mid, cost u) +
          ∑ u ∈ Exc, cost u := by
        have h1 := Finset.sum_union_inter (s₁ := Low ∪ Mid) (s₂ := Exc)
          (f := cost)
        have h2 := Finset.sum_union_inter (s₁ := Low) (s₂ := Mid)
          (f := cost)
        omega
  have hsplit : (((∑ u ∈ O, cost u) : ℕ) : ℝ) ≤
      (((∑ u ∈ Low, cost u) : ℕ) : ℝ) +
        (((∑ u ∈ Mid, cost u) : ℕ) : ℝ) +
          (((∑ u ∈ Exc, cost u) : ℕ) : ℝ) := by
    exact_mod_cast hsplitNat
  have hLowSub : Low ⊆ lowGcdCompatibleTwoWindowConditions
      n K H W A X p := by
    intro u hu
    have huData := Finset.mem_filter.mp hu
    have huOff := huData.1
    have huComp := (Finset.mem_sdiff.mp huOff).1
    exact Finset.mem_filter.mpr ⟨huComp, huData.2⟩
  have hLowNat : (∑ u ∈ Low, cost u) ≤
      ∑ u ∈ lowGcdCompatibleTwoWindowConditions n K H W A X p,
        cost u := Finset.sum_le_sum_of_subset hLowSub
  have hLowCast : (((∑ u ∈ Low, cost u) : ℕ) : ℝ) ≤
      ((∑ u ∈ lowGcdCompatibleTwoWindowConditions n K H W A X p,
        cost u : ℕ) : ℝ) := by exact_mod_cast hLowNat
  have hLowBound := lowGcdCompatible_budget_cast_le
    n hpos K H W A X p R
  have hLow : (((∑ u ∈ Low, cost u) : ℕ) : ℝ) ≤
      4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card := by
    exact hLowCast.trans (by simpa [cost] using hLowBound)
  have hMidSub : Mid ⊆ compatibleTwoWindowConditions n K H W A X p := by
    intro u hu
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
  have hMidHigh : ∀ u ∈ Mid, W < (n u.1.1).gcd p := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  have hMidLe : ∀ u ∈ Mid, (n u.1.1).gcd p ≤ Z := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.2
  have hMidBound := sparse_highGcd_budget_cast_le_of_gcd_le
    n hpos K H W A X p R Z Mid hMidSub hMidHigh hMidLe
  have hMid : (((∑ u ∈ Mid, cost u) : ℕ) : ℝ) ≤
      2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) := by
    simpa [cost] using hMidBound
  have hExcSub : Exc ⊆ compatibleTwoWindowConditions n K H W A X p := by
    intro u hu
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
  have hExcHigh : ∀ u ∈ Exc, W < (n u.1.1).gcd p := by
    intro u hu
    have hz := (Finset.mem_filter.mp hu).2
    exact lt_of_le_of_lt hWZ hz
  have hExcRed : ∀ u ∈ Exc,
      B < n u.1.1 / (n u.1.1).gcd p := by
    intro u hu
    have huData := Finset.mem_filter.mp hu
    have huOffData := Finset.mem_sdiff.mp huData.1
    have huComp := (Finset.mem_filter.mp huOffData.1).2
    have huBase := (Finset.mem_filter.mp huOffData.1).1
    have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
    have hsW := Finset.mem_range.mp huPair.2
    have hoff : u.1.2 ≠ w := by
      intro heq
      apply huOffData.2
      exact Finset.mem_filter.mpr ⟨huOffData.1, heq⟩
    have hlarge : scale * w < (n u.1.1).gcd (scale * n K) := by
      simpa [Z, p, scale, mul_assoc, mul_comm, mul_left_comm] using huData.2
    have hcomp : (n u.1.1).gcd (scale * n K) ∣
        (if u.2 then D - w + u.1.2 + X else D - w + u.1.2) := by
      by_cases hside : u.2 = true
      · simpa [twoWindowModulus, twoWindowOffset, p, A, scale, hside,
          mul_assoc, mul_comm, mul_left_comm] using huComp
      · have hsideFalse : u.2 = false := Bool.eq_false_of_not_eq_true hside
        simpa [twoWindowModulus, twoWindowOffset, p, A, scale, hsideFalse,
          mul_assoc, mul_comm, mul_left_comm] using huComp
    obtain ⟨hside, hincompat⟩ := reverseWindow_large_offCenter_data
      (n u.1.1) (n K) D w u.1.2 X scale v (hpos K) hD hsW
        hX hscale u.2 hcomp hoff hlarge
    have hm : n K < n u.1.1 := by
      have hj := (Finset.mem_filter.mp huPair.1).2
      exact hmono hj
    have hleftComp : (n u.1.1).gcd (scale * n K) ∣
        D - w + u.1.2 := by simpa [hside] using hcomp
    have hgt := reverseWindow_left_incompatible_reduced_modulus_gt
      (n u.1.1) (n K) D Q w u.1.2 scale B (hpos K) hm hD hQ
        hsW hscale hleftComp hincompat (by simpa [scale] using hsize)
    simpa [p, scale, mul_assoc, mul_comm, mul_left_comm] using hgt
  have hExcBound := sparse_highGcd_budget_cast_le_of_reduced_gt
    n hpos K H W A X p R B Exc hB hExcSub hExcHigh hExcRed
  have hExc : (((∑ u ∈ Exc, cost u) : ℕ) : ℝ) ≤
      2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) := by
    simpa [cost] using hExcBound
  exact hsplit.trans (add_le_add (add_le_add hLow hMid) hExc)

end Research
/-!
# Reverse-window centers outside a finite distinguished block
-/

namespace Research

open scoped BigOperators

/-- Reverse-window centers after deleting distinguished selected positions. -/
def reverseWindowOutsideBlockCenterConditions
    (n : ℕ → ℕ) (K H W A X p w : ℕ) (Block : Finset ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  (reverseWindowCenterConditions n K H W A X p w).filter fun u =>
    u.1.1 ∉ Block

/-- Compatible outside-block conditions other than the reverse centers. -/
def reverseWindowOutsideBlockOffCenterConditions
    (n : ℕ → ℕ) (K H W A X p w : ℕ) (Block : Finset ℕ) :
    Finset ((ℕ × ℕ) × Bool) :=
  compatibleOutsideTwoWindowConditions n K H W A X p Block \
    reverseWindowOutsideBlockCenterConditions n K H W A X p w Block

/-- Reduced moduli among outside-block reverse centers. -/
def reverseWindowOutsideBlockCenterReducedModuli
    (n : ℕ → ℕ) (K H W A X p w : ℕ) (Block : Finset ℕ) : Finset ℕ :=
  (reverseWindowOutsideBlockCenterConditions n K H W A X p w Block).image
    fun u => twoWindowModulus n u / (twoWindowModulus n u).gcd p

/-- The displayed center and off-center sets partition all compatible
outside-block conditions. -/
theorem reverseWindowOutsideBlock_partition
    (n : ℕ → ℕ) (K H W A X p w : ℕ) (Block : Finset ℕ) :
    reverseWindowOutsideBlockCenterConditions n K H W A X p w Block ∪
      reverseWindowOutsideBlockOffCenterConditions n K H W A X p w Block =
    compatibleOutsideTwoWindowConditions n K H W A X p Block := by
  apply Finset.union_sdiff_of_subset
  intro u hu
  have huOld := (Finset.mem_filter.mp hu).1
  have huNot := (Finset.mem_filter.mp hu).2
  have huCompat := (Finset.mem_filter.mp huOld).1
  have huBase := (Finset.mem_filter.mp huCompat).1
  have huSol := (Finset.mem_filter.mp huCompat).2
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨huBase, huNot⟩, huSol⟩

/-- The outside-block center family has at most two labels per later position. -/
theorem reverseWindowOutsideBlockCenterConditions_card_le
    (n : ℕ → ℕ) (K G W A X p w : ℕ) (Block : Finset ℕ) :
    (reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block).card ≤
      2 * (laterPositionRange K G).card := by
  classical
  let C := reverseWindowOutsideBlockCenterConditions
    n K G W A X p w Block
  let T := (laterPositionRange K G).product (Finset.univ : Finset Bool)
  let f : ((ℕ × ℕ) × Bool) → ℕ × Bool := fun u => (u.1.1, u.2)
  have hmap : Set.MapsTo f C T := by
    intro u hu
    have huOld := (Finset.mem_filter.mp hu).1
    have huCompat := (Finset.mem_filter.mp huOld).1
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huInner := (Finset.mem_product.mp
      (Finset.mem_product.mp huBase).1)
    exact Finset.mem_product.mpr ⟨huInner.1, Finset.mem_univ _⟩
  have hinj : Set.InjOn f C := by
    intro u hu v hv huv
    have huCenter := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hvCenter := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hj : u.1.1 = v.1.1 :=
      congrArg (fun z : ℕ × Bool => z.1) huv
    have hb : u.2 = v.2 :=
      congrArg (fun z : ℕ × Bool => z.2) huv
    have hs : u.1.2 = v.1.2 := by omega
    rcases u with ⟨⟨uj, us⟩, ub⟩
    rcases v with ⟨⟨vj, vs⟩, vb⟩
    simp only at hj hb hs
    subst vj
    subst vs
    subst vb
    rfl
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  simpa [C, T, Nat.mul_comm] using hc

/-- Canonical primes inherit the two-per-position center count. -/
theorem reverseWindowOutsideBlock_centerPrimeFactors_card_le
    (n : ℕ → ℕ) (K G W A X p w : ℕ) (Block : Finset ℕ) :
    (centerPrimeFactors
      (reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block)).card ≤
      2 * (laterPositionRange K G).card := by
  calc
    _ ≤ (reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block).card := Finset.card_image_le
    _ ≤ (reverseWindowOutsideBlockCenterConditions
        n K G W A X p w Block).card := Finset.card_image_le
    _ ≤ _ := reverseWindowOutsideBlockCenterConditions_card_le
      n K G W A X p w Block

/-- Every canonical center prime before `G` is at most a uniform threshold
bounding the intervening selected values. -/
theorem reverseWindowOutsideBlock_centerPrime_le_threshold
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G W A X p w B z : ℕ) (Block : Finset ℕ)
    (hvalues : ∀ j, K < j → j < G → n j ≤ B)
    (hz : z ∈ centerPrimeFactors
      (reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block)) :
    z ≤ B := by
  obtain ⟨q, hqQ, hqz⟩ :=
    (mem_centerPrimeFactors_iff
      (reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block) z).mp hz
  obtain ⟨u, huC, hqu⟩ := Finset.mem_image.mp hqQ
  have huOld := (Finset.mem_filter.mp huC).1
  have huCompat := (Finset.mem_filter.mp huOld).1
  have huBase := (Finset.mem_filter.mp huCompat).1
  have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
  have hjData := Finset.mem_filter.mp huPair.1
  have hjG := Finset.mem_range.mp hjData.1
  have hqLe : q ≤ n u.1.1 := by
    calc
      q = twoWindowModulus n u /
          (twoWindowModulus n u).gcd p := hqu.symm
      _ ≤ twoWindowModulus n u := Nat.div_le_self _ _
      _ = n u.1.1 := rfl
  have hzLe : z ≤ q := by
    rw [← hqz]
    exact Nat.minFac_le (by
      have hqpos : 0 < q := by
        rw [← hqu]
        exact Nat.div_pos
          (Nat.gcd_le_left p (hpos u.1.1))
          (Nat.gcd_pos_of_pos_left p (hpos u.1.1))
      exact hqpos)
  exact hzLe.trans (hqLe.trans (hvalues u.1.1 hjData.2 hjG))

/-- The canonical reverse-center CRT period before `G` is bounded by
`B^(2d)`, where `d` is the number of intervening positions. -/
theorem reverseWindowOutsideBlock_centerPrime_product_le_threshold_pow
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (K G W A X p w B : ℕ) (Block : Finset ℕ) (hB : 0 < B)
    (hvalues : ∀ j, K < j → j < G → n j ≤ B) :
    let S := centerPrimeFactors
      (reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block)
    let d := (laterPositionRange K G).card
    (∏ z ∈ S, z) ≤ B ^ (2 * d) := by
  let S := centerPrimeFactors
    (reverseWindowOutsideBlockCenterReducedModuli
      n K G W A X p w Block)
  let d := (laterPositionRange K G).card
  have hprod : (∏ z ∈ S, z) ≤ B ^ S.card := by
    apply Finset.prod_le_pow_card
    intro z hz
    exact reverseWindowOutsideBlock_centerPrime_le_threshold
      n hpos K G W A X p w B z Block hvalues hz
  exact hprod.trans (Nat.pow_le_pow_right hB
    (reverseWindowOutsideBlock_centerPrimeFactors_card_le
      n K G W A X p w Block))

/-- Actual outside-block reverse centers retain the standard scaled polynomial
protected density. -/
theorem exists_exact_scaled_polynomially_many_reverseWindow_outsideBlock_centers
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K G w D Q X V v : ℕ) (Block : Finset ℕ) (_hKG : K < G)
    (hD : w < D) (hDn : D < n K) (hQ : n K = Q * D)
    (hX : D + X = n K * (2 * v + 1))
    (horder : ∀ j, K < j → j < G → j ∉ Block →
      twoAdicOrder (n j) ≤ V) :
    let W := 2 * w + 1
    let A := D - w
    let p := (4 * n K) * 2 ^ V
    let C := reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block
    let Qmods := reverseWindowOutsideBlockCenterReducedModuli
      n K G W A X p w Block
    let S := centerPrimeFactors Qmods
    ∃ M : ℕ, 0 < M ∧ M = ∏ z ∈ S, z ∧ ∀ T : ℕ,
      2 * (T * M) ≤ (S.card + 1) * (S.card + 2) *
        (protectedCandidates C (twoWindowOffset A X)
          (twoWindowModulus n) p (T * M)).card := by
  classical
  let W := 2 * w + 1
  let A := D - w
  let p := (4 * n K) * 2 ^ V
  let scale := 4 * 2 ^ V
  let C := reverseWindowOutsideBlockCenterConditions
    n K G W A X p w Block
  let Qmods := reverseWindowOutsideBlockCenterReducedModuli
    n K G W A X p w Block
  have hcenterLow : A + w = D := by dsimp [A]; omega
  have hcenterHigh : A + w + X = n K * (2 * v + 1) := by
    rw [hcenterLow]
    exact hX
  have hQdata : ∀ q ∈ Qmods, Odd q ∧ 3 ≤ q := by
    intro q hqQ
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hqQ
    have huOld := (Finset.mem_filter.mp huC).1
    have huNot := (Finset.mem_filter.mp huC).2
    have huCompat := (Finset.mem_filter.mp huOld).1
    have huCenter := (Finset.mem_filter.mp huOld).2
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huComp := (Finset.mem_filter.mp huCompat).2
    have huPair := Finset.mem_product.mp (Finset.mem_product.mp huBase).1
    have hjData := Finset.mem_filter.mp huPair.1
    have hjG := Finset.mem_range.mp hjData.1
    have hKj := hjData.2
    have hm := hmono hKj
    have hord := horder u.1.1 hKj hjG huNot
    by_cases hside : u.2 = true
    · have hc : (n u.1.1).gcd p ∣ n K * (2 * v + 1) := by
        simpa [twoWindowModulus, twoWindowOffset, hside, huCenter,
          A, hcenterHigh] using huComp
      simpa [twoWindowModulus, p] using
        reverse_right_center_reduced_odd_ge_three
          (n u.1.1) (n K) V v hm (hpos K) hord (by simpa [p] using hc)
    · have hsideFalse : u.2 = false := Bool.eq_false_of_not_eq_true hside
      have hc : (n u.1.1).gcd p ∣ D := by
        simpa [twoWindowModulus, twoWindowOffset, hsideFalse, huCenter,
          A, hcenterLow] using huComp
      simpa [twoWindowModulus, p] using
        reverse_left_center_reduced_odd_ge_three
          (n u.1.1) (n K) D V hm (hpos K) (by omega) hord
            (by simpa [p] using hc) hDn
  have hQscale : ∀ q ∈ Qmods, q.gcd scale = 1 := by
    intro q hq
    have ho := (hQdata q hq).1
    have hc : q.Coprime (2 ^ (V + 2)) :=
      (Nat.coprime_two_right.mpr ho).pow_right (V + 2)
    have hs : scale = 2 ^ (V + 2) := by
      dsimp [scale]
      rw [pow_succ, pow_succ]
      ring
    rw [hs]
    exact hc.gcd_eq_one
  apply exists_exact_period_with_scaled_polynomially_many_reverse_centers
    Qmods C (fun u => u.2) (twoWindowOffset A X)
      (twoWindowModulus n) p Q scale (2 * v + 1)
  · exact fun q hq => (hQdata q hq).2
  · exact fun q hq => (hQdata q hq).1
  · exact hQscale
  · intro u huC
    have huOld := (Finset.mem_filter.mp huC).1
    have huCompat := (Finset.mem_filter.mp huOld).1
    have huCenter := (Finset.mem_filter.mp huOld).2
    have huComp := (Finset.mem_filter.mp huCompat).2
    let m := n u.1.1
    let g := m.gcd p
    let q := m / g
    refine ⟨q, Finset.mem_image.mpr ⟨u, huC, rfl⟩, ?_, ?_⟩
    · intro hsideFalse
      have hcompLow : g ∣ D := by
        simpa [g, m, twoWindowModulus, twoWindowOffset, hsideFalse,
          huCenter, A, hcenterLow] using huComp
      have hgpos : 0 < g := by
        dsimp [g, m, p]
        exact Nat.gcd_pos_of_pos_left _ (hpos u.1.1)
      have hcopFull : q.Coprime (p / g) := by
        dsimp [q, g, m]
        exact Nat.coprime_div_gcd_div_gcd hgpos
      have hgQp : g * Q ∣ p := by
        obtain ⟨z, hz⟩ := hcompLow
        refine ⟨scale * z, ?_⟩
        dsimp [p, scale] at *
        rw [hQ, hz]
        ring
      have hQdiv : Q ∣ p / g := by
        apply (Nat.dvd_div_iff_mul_dvd
          (by dsimp [g]; exact Nat.gcd_dvd_right _ _)).mpr
        simpa [mul_comm] using hgQp
      exact (hcopFull.of_dvd_right hQdiv).gcd_eq_one
    · intro t hbad
      by_cases hside : u.2 = true
      · have hc : g ∣ n K * (2 * v + 1) := by
          simpa [g, m, twoWindowModulus, twoWindowOffset, hside,
            huCenter, A, hcenterHigh] using huComp
        simp only [hside, ite_true]
        apply (reverse_right_center_divisibility_iff_reduced
          m (n K) V v t (hpos u.1.1) (by simpa [g, m, p] using hc)).mp
        simpa [m, p, twoWindowModulus, twoWindowOffset, hside,
          huCenter, A, hcenterHigh] using hbad
      · have hsideFalse : u.2 = false := Bool.eq_false_of_not_eq_true hside
        have hc : g ∣ D := by
          simpa [g, m, twoWindowModulus, twoWindowOffset, hsideFalse,
            huCenter, A, hcenterLow] using huComp
        simp only [hsideFalse, Bool.false_eq_true, ↓reduceIte]
        apply (reverse_left_center_divisibility_iff_reduced
          m (n K) D Q V t (hpos u.1.1) hQ
            (by simpa [g, m, p] using hc)).mp
        simpa [m, p, twoWindowModulus, twoWindowOffset, hsideFalse,
          huCenter, A, hcenterLow] using hbad

end Research
/-!
# Partial-center budget for reverse below-half windows
-/

namespace Research

open scoped BigOperators

/-- Filtering a finite target block can only remove full reverse off-center
conditions. -/
theorem reverseWindowOutsideBlockOffCenter_subset
    (n : ℕ → ℕ) (K H W A X p w : ℕ) (Block : Finset ℕ) :
    reverseWindowOutsideBlockOffCenterConditions n K H W A X p w Block ⊆
      reverseWindowOffCenterConditions n K H W A X p w := by
  intro u hu
  have huData := Finset.mem_sdiff.mp hu
  have huOutside := huData.1
  have huNotCenter := huData.2
  have huOutsideData := Finset.mem_filter.mp huOutside
  have huOldCompat : u ∈ compatibleTwoWindowConditions n K H W A X p :=
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp huOutsideData.1).1, huOutsideData.2⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨huOldCompat, ?_⟩
  intro huOldCenter
  apply huNotCenter
  exact Finset.mem_filter.mpr
    ⟨huOldCenter, (Finset.mem_filter.mp huOutsideData.1).2⟩

/-- Protecting reverse centers only before `G` leaves the true full filtered
off-center family plus the two center labels at each position in `[G,H)`. -/
theorem reverseWindow_partialOutsideBlock_subset
    (n : ℕ → ℕ) (K G H W A X p w : ℕ) (Block : Finset ℕ) :
    let C0 := reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    let Oall := reverseWindowOutsideBlockOffCenterConditions
      n K H W A X p w Block
    O ⊆ Oall ∪ lateAlignedCenterEnvelope G H w w := by
  classical
  dsimp only
  intro u huO
  have huData := Finset.mem_sdiff.mp huO
  have huCompatH := huData.1
  have huNotC0 := huData.2
  by_cases huCH : u ∈ reverseWindowOutsideBlockCenterConditions
      n K H W A X p w Block
  · apply Finset.mem_union.mpr
    right
    have huOldCenter := (Finset.mem_filter.mp huCH).1
    have huCenter := (Finset.mem_filter.mp huOldCenter).2
    have huCompat := (Finset.mem_filter.mp huOldCenter).1
    have huBase := (Finset.mem_filter.mp huCompat).1
    have huOuter := Finset.mem_product.mp huBase
    have huInner := Finset.mem_product.mp huOuter.1
    have hjRange := Finset.mem_filter.mp huInner.1
    have hjH := Finset.mem_range.mp hjRange.1
    have hKj := hjRange.2
    have hGj : G ≤ u.1.1 := by
      by_contra hnot
      have hjG : u.1.1 < G := by omega
      apply huNotC0
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp huCH).2⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, huCenter⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp huCompat).2⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, huInner.2⟩, huOuter.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjG, hKj⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hGj, hjH⟩,
      ?_⟩, Finset.mem_univ _⟩
    simp [huCenter]
  · exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_sdiff.mpr ⟨huCompatH, huCH⟩))

/-- Complete partial-center real budget for reverse windows. -/
theorem reverseWindow_finsetBlock_partialCenter_budget_cast_le
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K G H w D Q X V v R B : ℕ) (Block : Finset ℕ)
    (hKH : K < H) (hw : 0 < w) (hD : w < D) (hB : 0 < B)
    (hQ : n K = Q * D) (hX : D + X = n K * (2 * v + 1))
    (hsize : 2 * (4 * 2 ^ V) * B ^ 2 * w ≤ n K) :
    let W := 2 * w + 1
    let A := D - w
    let p := (4 * n K) * 2 ^ V
    let Z := (4 * 2 ^ V) * w
    let C0 := reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    ((∑ u ∈ O, (R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1) : ℕ) : ℝ) ≤
      (4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card) +
      2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) +
      2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) +
      4 * ((R : ℝ) * p *
        (∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)) +
        (Finset.Ico G H).card) := by
  classical
  let W := 2 * w + 1
  let A := D - w
  let p := (4 * n K) * 2 ^ V
  let Z := (4 * 2 ^ V) * w
  let C0 := reverseWindowOutsideBlockCenterConditions
    n K G W A X p w Block
  let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
  let Oall := reverseWindowOutsideBlockOffCenterConditions
    n K H W A X p w Block
  let Full := reverseWindowOffCenterConditions n K H W A X p w
  let Late := lateAlignedCenterEnvelope G H w w
  have hsub : O ⊆ Oall ∪ Late :=
    reverseWindow_partialOutsideBlock_subset n K G H W A X p w Block
  let cost : ((ℕ × ℕ) × Bool) → ℕ := fun u =>
    R / (twoWindowModulus n u /
      (twoWindowModulus n u).gcd p) + 1
  have hsplitNat : (∑ u ∈ O, cost u) ≤
      (∑ u ∈ Oall, cost u) + ∑ u ∈ Late, cost u := by
    calc
      _ ≤ ∑ u ∈ Oall ∪ Late, cost u := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := by
        have hu := Finset.sum_union_inter (s₁ := Oall) (s₂ := Late)
          (f := cost)
        omega
  have hsplit : (((∑ u ∈ O, cost u) : ℕ) : ℝ) ≤
      (((∑ u ∈ Oall, cost u) : ℕ) : ℝ) +
        (((∑ u ∈ Late, cost u) : ℕ) : ℝ) := by exact_mod_cast hsplitNat
  have hOsub : Oall ⊆ Full :=
    reverseWindowOutsideBlockOffCenter_subset n K H W A X p w Block
  have hOnat : (∑ u ∈ Oall, cost u) ≤ ∑ u ∈ Full, cost u :=
    Finset.sum_le_sum_of_subset hOsub
  have hOcast : (((∑ u ∈ Oall, cost u) : ℕ) : ℝ) ≤
      (((∑ u ∈ Full, cost u) : ℕ) : ℝ) := by exact_mod_cast hOnat
  have hfull := reverseWindow_offCenter_budget_cast_le
    n hpos hmono K H w D Q X V v R B hKH hw hD hB hQ hX hsize
  have hfull' : (((∑ u ∈ Full, cost u) : ℕ) : ℝ) ≤
      (4 * (R : ℝ) * W *
          (∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)) +
        4 * W * (laterPositionRange K H).card) +
      2 * (∑ j ∈ laterPositionRange K H,
        ((R : ℝ) * Z / n j + 1)) +
      2 * (laterPositionRange K H).card * ((R : ℝ) / B + 1) := by
    simpa [Full, cost, W, A, p, Z] using hfull
  have hp : 0 < p := by
    dsimp [p]
    exact mul_pos (mul_pos (by norm_num) (hpos K)) (pow_pos (by norm_num) V)
  have hlate := lateAlignedCenterEnvelope_budget_cast_le
    n hpos G H w w p R hp
  exact hsplit.trans (add_le_add (hOcast.trans hfull')
    (by simpa [Late, cost, p] using hlate))

end Research
/-!
# Bounded protected range for reverse below-half windows
-/

namespace Research

open scoped BigOperators


/-- A strict density margin yields a protected reverse-window search range
bounded by one CRT period plus an explicit endpoint cost. -/
theorem exists_bounded_reverseWindow_finsetBlock_protected_budget
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (K G H w Dtarget Q X V v B : ℕ) (Block : Finset ℕ)
    (hKG : K < G) (hKH : K < H) (hw : 0 < w)
    (hDtarget : w < Dtarget) (hDlt : Dtarget < n K) (hB : 0 < B)
    (hQ : n K = Q * Dtarget)
    (hX : Dtarget + X = n K * (2 * v + 1))
    (horder : ∀ j, K < j → j < G → j ∉ Block →
      twoAdicOrder (n j) ≤ V)
    (hsize : 2 * (4 * 2 ^ V) * B ^ 2 * w ≤ n K)
    (hdensity :
      let W := 2 * w + 1
      let A := Dtarget - w
      let p := (4 * n K) * 2 ^ V
      let Z := (4 * 2 ^ V) * w
      let Qmods := reverseWindowOutsideBlockCenterReducedModuli
        n K G W A X p w Block
      let S := centerPrimeFactors Qmods
      let D := (S.card + 1) * (S.card + 2)
      let Z₁ := (laterPositionRange K H).card
      let sigma₁ := ∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)
      let sigma₂ := ∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)
      (D : ℝ) *
        (4 * W * sigma₁ + 2 * Z * sigma₁ +
          2 * Z₁ / B + 4 * p * sigma₂) < 1) :
    let W := 2 * w + 1
    let A := Dtarget - w
    let p := (4 * n K) * 2 ^ V
    let C0 := reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block
    let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
    let Qmods := reverseWindowOutsideBlockCenterReducedModuli
      n K G W A X p w Block
    let S := centerPrimeFactors Qmods
    let D := (S.card + 1) * (S.card + 2)
    let Z₁ := (laterPositionRange K H).card
    let Z₂ := (Finset.Ico G H).card
    ∃ M R : ℕ,
      0 < M ∧ M = ∏ z ∈ S, z ∧ 0 < R ∧
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      R ≤ M + D * (4 * W * Z₁ + 4 * Z₁ + 4 * Z₂) := by
  classical
  let W := 2 * w + 1
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let Z := (4 * 2 ^ V) * w
  let C0 := reverseWindowOutsideBlockCenterConditions
    n K G W A X p w Block
  let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
  let Qmods := reverseWindowOutsideBlockCenterReducedModuli
    n K G W A X p w Block
  let S := centerPrimeFactors Qmods
  let D := (S.card + 1) * (S.card + 2)
  let Z₁ := (laterPositionRange K H).card
  let Z₂ := (Finset.Ico G H).card
  let sigma₁ : ℝ := ∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)
  let sigma₂ : ℝ := ∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)
  let alpha : ℝ := 4 * W * sigma₁ + 2 * Z * sigma₁ +
    2 * Z₁ / B + 4 * p * sigma₂
  let endpoint : ℕ := 4 * W * Z₁ + 4 * Z₁ + 4 * Z₂
  have hdensity' : (D : ℝ) * alpha < 1 := by
    simpa [W, A, p, Z, Qmods, S, D, Z₁, sigma₁, sigma₂, alpha]
      using hdensity
  obtain ⟨M, hM, hMeq, hprotected⟩ :=
    exists_exact_scaled_polynomially_many_reverseWindow_outsideBlock_centers
      n hpos hmono K G w Dtarget Q X V v Block hKG hDtarget hDlt hQ hX
        horder
  have hDpos : 0 < D := by dsimp [D]; positivity
  let delta : ℝ := 2 - (D : ℝ) * alpha
  have hdeltaOne : 1 < delta := by dsimp [delta]; nlinarith
  have hdelta : 0 < delta := lt_trans (by norm_num) hdeltaOne
  have hden : 0 < delta * (M : ℝ) :=
    mul_pos hdelta (by exact_mod_cast hM)
  let E : ℕ := D * endpoint
  let q : ℝ := (E : ℝ) / (delta * (M : ℝ))
  let T : ℕ := ⌊q⌋₊ + 1
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by positivity) hden.le
  have hqT : q < (T : ℝ) := by
    dsimp [T]
    simpa using Nat.lt_floor_add_one q
  have hTpos : 0 < T := by dsimp [T]; omega
  let R := T * M
  have hRpos : 0 < R := mul_pos hTpos hM
  have hendpoint : (E : ℝ) < delta * (R : ℝ) := by
    have hm : (E : ℝ) < (T : ℝ) * (delta * (M : ℝ)) := by
      apply (div_lt_iff₀ hden).mp
      simpa [q] using hqT
    calc
      (E : ℝ) < (T : ℝ) * (delta * (M : ℝ)) := hm
      _ = delta * (R : ℝ) := by dsimp [R]; push_cast; ring
  have hRbound : R ≤ M + E := by
    have hfloor : ((⌊q⌋₊ : ℕ) : ℝ) ≤ q := Nat.floor_le hqnonneg
    have hTle : (T : ℝ) ≤ q + 1 := by
      dsimp [T]
      push_cast
      linarith
    have hqM : q * (M : ℝ) = (E : ℝ) / delta := by
      dsimp [q]
      field_simp
    have hdivle : (E : ℝ) / delta ≤ (E : ℝ) := by
      apply (div_le_iff₀ hdelta).mpr
      have hEnonneg : (0 : ℝ) ≤ E := by positivity
      nlinarith
    have hreal : (R : ℝ) ≤ (M + E : ℕ) := by
      calc
        (R : ℝ) = (T : ℝ) * (M : ℝ) := by simp [R]
        _ ≤ (q + 1) * (M : ℝ) := by gcongr
        _ = q * (M : ℝ) + (M : ℝ) := by ring
        _ = (E : ℝ) / delta + (M : ℝ) := by rw [hqM]
        _ ≤ (E : ℝ) + (M : ℝ) := by gcongr
        _ = (M + E : ℕ) := by push_cast; ring
    exact_mod_cast hreal
  let Budget := ∑ u ∈ O, (R / (twoWindowModulus n u /
    (twoWindowModulus n u).gcd p) + 1)
  have hBudgetReal : (Budget : ℝ) ≤ (R : ℝ) * alpha + endpoint := by
    have hb := reverseWindow_finsetBlock_partialCenter_budget_cast_le
      n hpos hmono K G H w Dtarget Q X V v R B Block
        hKH hw hDtarget hB hQ hX hsize
    have hb' : (Budget : ℝ) ≤
        (4 * (R : ℝ) * W * sigma₁ + 4 * W * Z₁) +
        2 * (∑ j ∈ laterPositionRange K H,
          ((R : ℝ) * Z / n j + 1)) +
        2 * Z₁ * ((R : ℝ) / B + 1) +
        4 * ((R : ℝ) * p * sigma₂ + Z₂) := by
      simpa [Budget, O, C0, W, A, p, Z, sigma₁, sigma₂, Z₁, Z₂]
        using hb
    calc
      (Budget : ℝ) ≤
          (4 * (R : ℝ) * W * sigma₁ + 4 * W * Z₁) +
          2 * (∑ j ∈ laterPositionRange K H,
            ((R : ℝ) * Z / n j + 1)) +
          2 * Z₁ * ((R : ℝ) / B + 1) +
          4 * ((R : ℝ) * p * sigma₂ + Z₂) := hb'
      _ = (R : ℝ) * alpha + endpoint := by
        dsimp [alpha, endpoint]
        push_cast
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hsum : ∑ j ∈ laterPositionRange K H,
            ((R : ℝ) * Z / n j) = (R : ℝ) * Z * sigma₁ := by
          dsimp [sigma₁]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [hsum]
        ring
  have hDBudget : D * Budget < 2 * R := by
    have hmain : (D : ℝ) * (Budget : ℝ) < 2 * (R : ℝ) := by
      have hscaled := mul_le_mul_of_nonneg_left hBudgetReal
        (show (0 : ℝ) ≤ D by positivity)
      dsimp [delta, E] at hendpoint
      push_cast at hendpoint hscaled
      nlinarith
    exact_mod_cast hmain
  have hprot := hprotected T
  have hBudgetCard : Budget <
      (protectedCandidates C0 (twoWindowOffset A X)
        (twoWindowModulus n) p R).card := by
    have hchain : D * Budget < D *
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card := by
      calc
        D * Budget < 2 * R := hDBudget
        _ ≤ D * (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card := by
            simpa [R, D, S, Qmods, C0, W, A, p] using hprot
    exact (Nat.mul_lt_mul_left hDpos).mp hchain
  refine ⟨M, R, hM, ?_, hRpos, hBudgetCard, ?_⟩
  · simpa [S, Qmods, W, A, p] using hMeq
  · simpa [E, endpoint, D, Z₁, Z₂, S, Qmods, W, A, p] using hRbound

end Research
/-!
# Logarithmic position bound for a polynomial value threshold
-/

namespace Research

/-- Crossing the value threshold `n_K W^8` needs only logarithmically many
ratio-doubling blocks. -/
theorem exists_logarithmic_polynomial_threshold_package
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (K W : ℕ) (hW : 0 < W) :
    let B := n K * W ^ 8
    let l := Nat.clog 2 W
    let Q := q * (8 * l + 1)
    ∃ G : ℕ, K < G ∧ B < n G ∧
      (∀ j, K < j → j < G → n j ≤ B) ∧
      G ≤ K + Q ∧ (laterPositionRange K G).card ≤ Q := by
  let B := n K * W ^ 8
  let l := Nat.clog 2 W
  let Q := q * (8 * l + 1)
  have hWle : W ≤ 2 ^ l := by
    dsimp [l]
    exact Nat.le_pow_clog (by norm_num) W
  have hWpow : W ^ 8 < 2 ^ (8 * l + 1) := by
    have hp : W ^ 8 ≤ (2 ^ l) ^ 8 := Nat.pow_le_pow_left hWle 8
    calc
      W ^ 8 ≤ (2 ^ l) ^ 8 := hp
      _ = 2 ^ (8 * l) := by rw [← pow_mul]; congr 1; omega
      _ < 2 ^ (8 * l + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbase : (2 : ℝ) ^ (8 * l + 1) ≤
      (c ^ q) ^ (8 * l + 1) :=
    pow_le_pow_left₀ (by norm_num) hq (8 * l + 1)
  have hcQ : (2 : ℝ) ^ (8 * l + 1) ≤ c ^ Q := by
    calc
      _ ≤ (c ^ q) ^ (8 * l + 1) := hbase
      _ = c ^ (q * (8 * l + 1)) := (pow_mul c q (8 * l + 1)).symm
      _ = c ^ Q := rfl
  have hcross : (B : ℝ) < c ^ Q * (n K : ℝ) := by
    have hnreal : (0 : ℝ) < n K := by exact_mod_cast hpos K
    have hpowReal : ((W ^ 8 : ℕ) : ℝ) <
        (2 : ℝ) ^ (8 * l + 1) := by exact_mod_cast hWpow
    have hlt : ((W ^ 8 : ℕ) : ℝ) < c ^ Q := hpowReal.trans_le hcQ
    have hm := mul_lt_mul_of_pos_right hlt hnreal
    simpa [B, mul_comm] using hm
  have hKB : n K ≤ B := by
    dsimp [B]
    have hone : 1 ≤ W ^ 8 := one_le_pow₀ (by omega)
    nlinarith
  exact exists_first_index_above_with_position_bound
    n hmono c hc hratio K B Q hKB hcross

end Research
/-!
# Logarithmic cutoff for reverse-window protected budgets
-/

namespace Research

open scoped BigOperators

/-- Replace finite reciprocal sums and center-prime count by ratio-tail and
position bounds in the reverse-window density condition. -/
theorem reverseWindow_density_of_adaptive_bounds
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (K G H w Dtarget X V B : ℕ) (Block : Finset ℕ)
    (hbound :
      let W := 2 * w + 1
      let p := (4 * n K) * 2 ^ V
      let Z := (4 * 2 ^ V) * w
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      (Dmax : ℝ) *
        ((4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / B +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1) :
    let W := 2 * w + 1
    let A := Dtarget - w
    let p := (4 * n K) * 2 ^ V
    let Z := (4 * 2 ^ V) * w
    let Qmods := reverseWindowOutsideBlockCenterReducedModuli
      n K G W A X p w Block
    let S := centerPrimeFactors Qmods
    let D := (S.card + 1) * (S.card + 2)
    let Z₁ := (laterPositionRange K H).card
    let sigma₁ := ∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)
    let sigma₂ := ∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)
    (D : ℝ) *
      (4 * W * sigma₁ + 2 * Z * sigma₁ +
        2 * Z₁ / B + 4 * p * sigma₂) < 1 := by
  let W := 2 * w + 1
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let Z := (4 * 2 ^ V) * w
  let Qmods := reverseWindowOutsideBlockCenterReducedModuli
    n K G W A X p w Block
  let S := centerPrimeFactors Qmods
  let d := (laterPositionRange K G).card
  let D := (S.card + 1) * (S.card + 2)
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Z₁ := (laterPositionRange K H).card
  let sigma₁ : ℝ := ∑ j ∈ laterPositionRange K H, ((n j : ℝ)⁻¹)
  let sigma₂ : ℝ := ∑ j ∈ Finset.Ico G H, ((n j : ℝ)⁻¹)
  have hScard : S.card ≤ 2 * d :=
    reverseWindowOutsideBlock_centerPrimeFactors_card_le
      n K G W A X p w Block
  have hD : D ≤ Dmax := by
    dsimp [D, Dmax]
    exact Nat.mul_le_mul (Nat.add_le_add_right hScard 1)
      (Nat.add_le_add_right hScard 2)
  have htail₁ := sum_laterPositionRange_inv_le
    n hpos c hc hratio K H
  have htail₂ := sum_Ico_inv_le_from n hpos c hc hratio G H
  have hZ₁ : Z₁ ≤ H := by
    dsimp [Z₁]
    calc
      (laterPositionRange K H).card ≤ (Finset.range H).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = H := Finset.card_range H
  have hinner :
      4 * (W : ℝ) * sigma₁ + 2 * (Z : ℝ) * sigma₁ +
          2 * (Z₁ : ℝ) / B + 4 * (p : ℝ) * sigma₂ ≤
        (4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / B +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹) := by
    have hBnonneg : (0 : ℝ) ≤ B := by positivity
    have hZcast : (Z₁ : ℝ) ≤ H := by exact_mod_cast hZ₁
    calc
      4 * (W : ℝ) * sigma₁ + 2 * (Z : ℝ) * sigma₁ +
          2 * (Z₁ : ℝ) / B + 4 * (p : ℝ) * sigma₂ ≤
        4 * W * (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * Z * (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / B +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹) := by
            gcongr
      _ = (4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / B +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹) := by ring
  have hDreal : (D : ℝ) ≤ Dmax := by exact_mod_cast hD
  calc
    (D : ℝ) * (4 * W * sigma₁ + 2 * Z * sigma₁ +
        2 * Z₁ / B + 4 * p * sigma₂) ≤
      (Dmax : ℝ) *
        ((4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / B +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) := by
      gcongr
    _ < 1 := by simpa [W, p, Z, d, Dmax] using hbound

/-- Explicit logarithmic cutoff position for reverse-window budgets. -/
def reverseWindowLogCutoffPosition
    (n : ℕ → ℕ) (K G Bval w Dtarget X V q : ℕ) : ℕ :=
  let W := 2 * w + 1
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let d := (laterPositionRange K G).card
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := Bval ^ (2 * d)
  let U := A + p * Mmax + X + W
  let Vaff := 12 * p * Dmax * W
  let A₀ := U + Vaff * G
  let B₀ := Vaff * q
  let N := A₀ + B₀ + 1
  let t := Nat.clog 2 N
  G + q * (4 * t + 4)

/-- At the standard logarithmic cutoff, adaptive density supplies a valid
reverse-window protected range and a coefficient cutoff. -/
theorem exists_logarithmic_reverseWindow_finsetBlock_budget
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qratio : ℕ) (hq : (2 : ℝ) ≤ c ^ qratio)
    (K G Bval w Dtarget Q X V v Bexc : ℕ) (Block : Finset ℕ)
    (hKG : K < G) (hBval : 0 < Bval)
    (hvalues : ∀ j, K < j → j < G → n j ≤ Bval)
    (hw : 0 < w) (hDtarget : w < Dtarget) (hDlt : Dtarget < n K)
    (hBexc : 0 < Bexc) (hQ : n K = Q * Dtarget)
    (hX : Dtarget + X = n K * (2 * v + 1))
    (horder : ∀ j, K < j → j < G → j ∉ Block →
      twoAdicOrder (n j) ≤ V)
    (hsize : 2 * (4 * 2 ^ V) * Bexc ^ 2 * w ≤ n K)
    (hdensity :
      let W := 2 * w + 1
      let p := (4 * n K) * 2 ^ V
      let Z := (4 * 2 ^ V) * w
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let H := reverseWindowLogCutoffPosition
        n K G Bval w Dtarget X V qratio
      (Dmax : ℝ) *
        ((4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / Bexc +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1) :
    let W := 2 * w + 1
    let A := Dtarget - w
    let p := (4 * n K) * 2 ^ V
    let H := reverseWindowLogCutoffPosition
      n K G Bval w Dtarget X V qratio
    let C0 := reverseWindowOutsideBlockCenterConditions
      n K G W A X p w Block
    ∃ R : ℕ, 0 < R ∧
      let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
      (∑ u ∈ O, (R / (twoWindowModulus n u /
        (twoWindowModulus n u).gcd p) + 1)) <
        (protectedCandidates C0 (twoWindowOffset A X)
          (twoWindowModulus n) p R).card ∧
      A + p * R + X + W < n H := by
  classical
  let W := 2 * w + 1
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let d := (laterPositionRange K G).card
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := Bval ^ (2 * d)
  let U := A + p * Mmax + X + W
  let Vaff := 12 * p * Dmax * W
  let A₀ := U + Vaff * G
  let B₀ := Vaff * qratio
  let N := A₀ + B₀ + 1
  let t := Nat.clog 2 N
  let H := G + qratio * (4 * t + 4)
  have hAff := logarithmic_ratio_cutoff_dominating_affine
    n hpos c hc hratio qratio hq G U Vaff
  have hGH : G ≤ H := by omega
  have hKH : K < H := hKG.trans_le hGH
  have haffine : U + Vaff * H < n H := by
    simpa [A₀, B₀, N, t, H] using hAff.2
  have hdensityH := reverseWindow_density_of_adaptive_bounds
    n hpos c hc hratio K G H w Dtarget X V Bexc Block
      (by simpa [W, p, d, Dmax, H,
        reverseWindowLogCutoffPosition, A₀, B₀, N, t, U, Vaff]
        using hdensity)
  obtain ⟨M, R, hM, hMeq, hR, hbudget, hRbound⟩ :=
    exists_bounded_reverseWindow_finsetBlock_protected_budget
      n hpos hmono K G H w Dtarget Q X V v Bexc Block hKG hKH hw
        hDtarget hDlt hBexc hQ hX horder hsize hdensityH
  have hMle : M ≤ Mmax := by
    rw [hMeq]
    dsimp [Mmax]
    exact reverseWindowOutsideBlock_centerPrime_product_le_threshold_pow
      n hpos K G W A X p w Bval Block hBval hvalues
  let Qmods := reverseWindowOutsideBlockCenterReducedModuli
    n K G W A X p w Block
  let S := centerPrimeFactors Qmods
  let Dfac := (S.card + 1) * (S.card + 2)
  have hDle : Dfac ≤ Dmax := by
    have hScard : S.card ≤ 2 * d :=
      reverseWindowOutsideBlock_centerPrimeFactors_card_le
        n K G W A X p w Block
    dsimp [Dfac, Dmax]
    exact Nat.mul_le_mul (Nat.add_le_add_right hScard 1)
      (Nat.add_le_add_right hScard 2)
  have hZ₁ : (laterPositionRange K H).card ≤ H := by
    calc
      _ ≤ (Finset.range H).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = H := Finset.card_range H
  have hZ₂ : (Finset.Ico G H).card ≤ H := by simp
  have hendpoint : Dfac *
      (4 * W * (laterPositionRange K H).card +
        4 * (laterPositionRange K H).card +
        4 * (Finset.Ico G H).card) ≤
      12 * Dmax * W * H := by
    calc
      _ ≤ Dmax * (4 * W * H + 4 * H + 4 * H) := by gcongr
      _ ≤ Dmax * (12 * W * H) := by
        gcongr
        have hWpos : 0 < W := by dsimp [W]; omega
        nlinarith
      _ = 12 * Dmax * W * H := by ring
  have hRcoarse : R ≤ Mmax + 12 * Dmax * W * H := by
    calc
      R ≤ M + Dfac *
          (4 * W * (laterPositionRange K H).card +
            4 * (laterPositionRange K H).card +
            4 * (Finset.Ico G H).card) := by
        simpa [Dfac, S, Qmods, W, A, p] using hRbound
      _ ≤ Mmax + 12 * Dmax * W * H :=
        Nat.add_le_add hMle hendpoint
  have hcut : A + p * R + X + W < n H := by
    have hcost : A + p * R + X + W ≤ U + Vaff * H := by
      calc
        _ ≤ A + p * (Mmax + 12 * Dmax * W * H) + X + W := by gcongr
        _ = U + Vaff * H := by dsimp [U, Vaff]; ring
    exact hcost.trans_lt haffine
  refine ⟨R, hR, ?_⟩
  simpa [W, A, p, H, reverseWindowLogCutoffPosition,
    d, Dmax, Mmax, U, Vaff, A₀, B₀, N, t] using And.intro hbudget hcut

end Research
/-!
# Complete logarithmic reverse-window gate for quadratic totals
-/

namespace Research

open Real goldenRatio
open scoped BigOperators

/-- A reverse isolated finite target block, the logarithmic reverse protected
budget, and cutoff norm caps contradict any fixed scaled golden total. -/
theorem logarithmic_reverseWindow_finsetBlock_pair_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (qratio : ℕ) (hq : (2 : ℝ) ≤ c ^ qratio)
    (K G Bval w Dtarget Q X V v Bexc : ℕ) (Block : Finset ℕ)
    (hKG : K < G) (hBval : 0 < Bval)
    (hvalues : ∀ j, K < j → j < G → n j ≤ Bval)
    (hw : 0 < w) (hDtarget : w < Dtarget) (hDlt : Dtarget < n K)
    (hBexc : 0 < Bexc) (hQ : n K = Q * Dtarget)
    (hXcenter : Dtarget + X = n K * (2 * v + 1))
    (horder : ∀ j, K < j → j < G → j ∉ Block →
      twoAdicOrder (n j) ≤ V)
    (hsize : 2 * (4 * 2 ^ V) * Bexc ^ 2 * w ≤ n K)
    (hKB : K ∈ Block) (hBlockUpper : ∀ k ∈ Block, k < G)
    (hprefix : sharpPrefixPeriod n K ∣ X)
    (hblockPeriod : ∀ k ∈ Block,
      fibLambertPeriod (n k) ∣ (4 * n K) * 2 ^ V)
    (htargetPre : ∀ s < w,
      selectedPositionFinsetCoeff n Block (Dtarget - w + s + X) =
        selectedPositionFinsetCoeff n Block (Dtarget - w + s))
    (htarget : selectedPositionFinsetCoeff n Block
        (Dtarget - w + w + X) ≠
      selectedPositionFinsetCoeff n Block (Dtarget - w + w))
    (htargetPost : ∀ s < w,
      selectedPositionFinsetCoeff n Block
          (Dtarget - w + w + 1 + s + X) =
        selectedPositionFinsetCoeff n Block
          (Dtarget - w + w + 1 + s))
    (hdensity :
      let W := 2 * w + 1
      let p := (4 * n K) * 2 ^ V
      let Z := (4 * 2 ^ V) * w
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      let H := reverseWindowLogCutoffPosition
        n K G Bval w Dtarget X V qratio
      (Dmax : ℝ) *
        ((4 * W + 2 * Z) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * H / Bexc +
          4 * p * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1)
    (hpostCap :
      let H := reverseWindowLogCutoffPosition
        n K G Bval w Dtarget X V qratio
      (φ⁻¹) ^ (w + 1) * (2 * cutoffTailCap H) < 1)
    (hpreCap :
      let H := reverseWindowLogCutoffPosition
        n K G Bval w Dtarget X V qratio
      (φ⁻¹) ^ w * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) <
        (((qden : ℕ) : ℝ)⁻¹) ^ 2) :
    False := by
  classical
  let W := 2 * w + 1
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let H := reverseWindowLogCutoffPosition
    n K G Bval w Dtarget X V qratio
  let C0 := reverseWindowOutsideBlockCenterConditions
    n K G W A X p w Block
  let O := compatibleOutsideTwoWindowConditions n K H W A X p Block \ C0
  obtain ⟨R, hR, hbudget, hcut⟩ :=
    exists_logarithmic_reverseWindow_finsetBlock_budget
      n hpos hmono c hc hratio qratio hq K G Bval w Dtarget Q X V v
        Bexc Block hKG hBval hvalues hw hDtarget hDlt hBexc hQ hXcenter
        horder hsize hdensity
  have hA : 0 < A := by dsimp [A]; omega
  have hWeq : W = w + 1 + w := by dsimp [W]; omega
  have hGH : G ≤ H := by
    dsimp [H, reverseWindowLogCutoffPosition]
    omega
  have hKH : K < H := hKG.trans_le hGH
  have hCsub : C0 ⊆
      compatibleOutsideTwoWindowConditions n K H W A X p Block := by
    intro u hu
    have huOldG := (Finset.mem_filter.mp hu).1
    have huNot := (Finset.mem_filter.mp hu).2
    have huCompatG := (Finset.mem_filter.mp huOldG).1
    have huCenter := (Finset.mem_filter.mp huOldG).2
    have huData := Finset.mem_filter.mp huCompatG
    have huOuter := Finset.mem_product.mp huData.1
    have huInner := Finset.mem_product.mp huOuter.1
    have hjData := Finset.mem_filter.mp huInner.1
    apply Finset.mem_filter.mpr
    refine ⟨?_, huData.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, huNot⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, huInner.2⟩, huOuter.2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hjData.1).trans_le hGH),
        hjData.2⟩
  have hpartition : C0 ∪ O =
      compatibleOutsideTwoWindowConditions n K H W A X p Block :=
    Finset.union_sdiff_of_subset hCsub
  have hperiod : ∀ k < K, fibLambertPeriod (n k) ∣ X := by
    intro k hk
    exact dvd_trans (fibLambertPeriod_dvd_sharpPrefixPeriod n hk) hprefix
  have hp : 0 < p := by
    dsimp [p]
    exact mul_pos (mul_pos (by norm_num) (hpos K)) (pow_pos (by norm_num) V)
  have hnorm := uniform_finsetBlock_protected_pair_norm_bounds_of_cutoff
    n hpos hmono qden Tconj H w w A X p R hp
      (by simpa [A, p, H, ← hWeq] using hcut)
      (by simpa [H] using hpostCap)
      (by simpa [H] using hpreCap)
  exact finsetBlock_protected_sandwiched_mismatch_pair_contradiction
    n hpos hmono qden hqden T Tconj hsum htotal
      K H w w A X p R Block hA hKH hKB
      (fun k hk => (hBlockUpper k hk).trans_le hGH)
      hperiod hblockPeriod
      (by simpa [A] using htargetPre)
      (by simpa [A] using htarget)
      (by simpa [A] using htargetPost)
      C0 O (by simpa [← hWeq] using hpartition)
      (by simpa [A, p, W, H] using hbudget)
      (by simpa [A, p, H, ← hWeq] using hcut) hnorm.1 hnorm.2

end Research
/-!
# Polynomial upper bounds for the logarithmic reverse-window cutoff
-/

namespace Research


/-- A ratio-doubling block bounds a selected position by the binary logarithm
of its selected value. -/
theorem position_le_ratioBlock_mul_clog_target
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q K : ℕ) (hq : (2 : ℝ) ≤ c ^ q) :
    K ≤ q * (Nat.clog 2 (n K) + 1) := by
  have hqpos : 0 < q := by
    by_contra hnot
    have hq0 : q = 0 := by omega
    rw [hq0, pow_zero] at hq
    norm_num at hq
  let a := K / q
  have hqa : q * a ≤ K := by
    dsimp [a]
    simpa [mul_comm] using Nat.div_mul_le_self K q
  have hgrowth := ratio_gap_geometric_growth_from
    n c (le_of_lt (lt_trans zero_lt_one hc)) hratio 0 (q * a)
  have hpow : (2 : ℝ) ^ a ≤ (c ^ q) ^ a :=
    pow_le_pow_left₀ (by norm_num) hq a
  have hca : (c ^ q) ^ a = c ^ (q * a) := (pow_mul c q a).symm
  have hn0 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hpos 0
  have htwoReal : (2 : ℝ) ^ a ≤ n K := by
    calc
      (2 : ℝ) ^ a ≤ (c ^ q) ^ a := hpow
      _ = c ^ (q * a) := hca
      _ ≤ c ^ (q * a) * (n 0 : ℝ) := by
        have hcPow : 0 ≤ c ^ (q * a) := by positivity
        nlinarith
      _ ≤ n (q * a) := by simpa using hgrowth
      _ ≤ n K := by exact_mod_cast hmono.monotone hqa
  have htwoNat : 2 ^ a ≤ n K := by exact_mod_cast htwoReal
  have haclog : a ≤ Nat.clog 2 (n K) := by
    rw [← Nat.clog_pow 2 a (by norm_num)]
    exact Nat.clog_mono (by norm_num) (by norm_num) htwoNat
  have hKlt : K < q * (a + 1) := by
    simpa [a] using Nat.lt_mul_div_succ K hqpos
  exact (Nat.le_of_lt hKlt).trans
    (Nat.mul_le_mul_left q (Nat.add_le_add_right haclog 1))

/-- A target bounded by an eighth power of `4W` has logarithmic size at
most `8(clog₂ W+2)`. -/
theorem clog_target_le_eight_mul_clog_window_add_two
    (m W : ℕ) (hm : m ≤ (4 * W) ^ 8) :
    Nat.clog 2 m ≤ 8 * (Nat.clog 2 W + 2) := by
  let l := Nat.clog 2 W
  have hW : W ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) W
  have h4W : 4 * W ≤ 2 ^ (l + 2) := by
    calc
      4 * W ≤ 4 * 2 ^ l := Nat.mul_le_mul_left 4 hW
      _ = 2 ^ (l + 2) := by rw [pow_add]; norm_num; ring
  have hp : (4 * W) ^ 8 ≤ 2 ^ (8 * (l + 2)) := by
    calc
      _ ≤ (2 ^ (l + 2)) ^ 8 := Nat.pow_le_pow_left h4W 8
      _ = 2 ^ (8 * (l + 2)) := by rw [← pow_mul]; congr 1; omega
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  exact hm.trans hp

/-- Ratio position bound expressed only through the logarithmic window size. -/
theorem position_le_seventeen_ratio_clogWindow
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q K W : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (hn : n K ≤ (4 * W) ^ 8) :
    K ≤ 17 * q * (Nat.clog 2 W + 1) := by
  have hK := position_le_ratioBlock_mul_clog_target
    n hpos hmono c hc hratio q K hq
  have hclog := clog_target_le_eight_mul_clog_window_add_two (n K) W hn
  calc
    K ≤ q * (Nat.clog 2 (n K) + 1) := hK
    _ ≤ q * (8 * (Nat.clog 2 W + 2) + 1) := by gcongr
    _ ≤ 17 * q * (Nat.clog 2 W + 1) := by
      nlinarith

/-- A target-specific upper bound for the reverse logarithmic cutoff.  The
bound is quadratic in the binary window length, rather than polynomial in the
target value. -/
theorem reverseWindowLogCutoffPosition_le_binaryWindowBound
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q K G w Dtarget X V : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (hDlt : Dtarget < n K)
    (hn : n K ≤ (4 * (2 * w + 1)) ^ 8)
    (hG : G ≤ K + q * (8 * Nat.clog 2 (2 * w + 1) + 1))
    (hd : (laterPositionRange K G).card ≤
      q * (8 * Nat.clog 2 (2 * w + 1) + 1))
    (hX : X < (2 * n K) * sharpPrefixPeriod n K) :
    reverseWindowLogCutoffPosition
      n K G (n K * (2 * w + 1) ^ 8) w Dtarget X V q ≤
      50000 * (q + V + 2) ^ 3 *
        (Nat.clog 2 (2 * w + 1) + 1) ^ 2 := by
  let W := 2 * w + 1
  let l := Nat.clog 2 W
  let L := l + 1
  let C := q + V + 2
  let d := (laterPositionRange K G).card
  let Bval := n K * W ^ 8
  let A := Dtarget - w
  let p := (4 * n K) * 2 ^ V
  let Dmax := (2 * d + 1) * (2 * d + 2)
  let Mmax := Bval ^ (2 * d)
  let U := A + p * Mmax + X + W
  let Vaff := 12 * p * Dmax * W
  let A₀ := U + Vaff * G
  let B₀ := Vaff * q
  let N := A₀ + B₀ + 1
  let E := 10000 * C ^ 2 * L ^ 2
  have hLpos : 0 < L := by dsimp [L]; omega
  have hCpos : 0 < C := by dsimp [C]; omega
  have hWpow : W ≤ 2 ^ l := by
    dsimp [l]
    exact Nat.le_pow_clog (by norm_num) W
  have hnPow : n K ≤ 2 ^ (24 * L) := by
    have hclog := clog_target_le_eight_mul_clog_window_add_two
      (n K) W (by simpa [W] using hn)
    apply (Nat.clog_le_iff_le_pow (by norm_num)).mp
    calc
      Nat.clog 2 (n K) ≤ 8 * (l + 2) := by simpa [l] using hclog
      _ ≤ 24 * L := by dsimp [L]; nlinarith
  have hK : K ≤ 17 * q * L := by
    simpa [W, l, L] using position_le_seventeen_ratio_clogWindow
      n hpos hmono c hc hratio q K W hq (by simpa [W] using hn)
  have hQpos : q * (8 * l + 1) ≤ 9 * q * L := by
    calc
      q * (8 * l + 1) ≤ q * (9 * L) := by
        apply Nat.mul_le_mul_left
        dsimp [L]
        omega
      _ = 9 * q * L := by ring
  have hG' : G ≤ 26 * q * L := by
    calc
      G ≤ K + q * (8 * l + 1) := by simpa [W, l] using hG
      _ ≤ 17 * q * L + 9 * q * L := Nat.add_le_add hK hQpos
      _ = 26 * q * L := by ring
  have hd' : d ≤ 9 * q * L := by
    have hd0 : d ≤ q * (8 * l + 1) := by
      simpa [d, W, l] using hd
    exact hd0.trans hQpos
  have hFourN : 4 * n K ≤ 2 ^ (26 * L) := by
    have h4 : 4 ≤ 2 ^ 2 := by norm_num
    have hm := mul_le_two_pow_add h4 hnPow
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hP : sharpPrefixPeriod n K ≤ 2 ^ (442 * q * L ^ 2) := by
    have hp0 := sharpPrefixPeriod_le_pow_target n hpos hmono K
    have hp1 := pow_le_two_pow_mul hFourN K
    calc
      sharpPrefixPeriod n K ≤ (4 * n K) ^ K := hp0
      _ ≤ 2 ^ ((26 * L) * K) := hp1
      _ ≤ 2 ^ (442 * q * L ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by
          calc
            (26 * L) * K ≤ (26 * L) * (17 * q * L) :=
              Nat.mul_le_mul_left (26 * L) hK
            _ = 442 * q * L ^ 2 := by ring)
  have hTwoN : 2 * n K ≤ 2 ^ (25 * L) := by
    have h2 : 2 ≤ 2 ^ 1 := by norm_num
    have hm := mul_le_two_pow_add h2 hnPow
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hXpow : X ≤ 2 ^ (467 * (q + 1) * L ^ 2) := by
    have hxle : X ≤ (2 * n K) * sharpPrefixPeriod n K := hX.le
    have hm := mul_le_two_pow_add hTwoN hP
    exact hxle.trans (hm.trans
      (pow_le_pow_right₀ (by norm_num) (by
        have hLL : L ≤ (q + 1) * L ^ 2 := by
          calc
            L ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_self L
            _ ≤ (q + 1) * L ^ 2 := by
              have hq1 : 1 ≤ q + 1 := by omega
              simpa using Nat.mul_le_mul_right (L ^ 2) hq1
        have hfirst : 25 * L ≤ 25 * ((q + 1) * L ^ 2) :=
          Nat.mul_le_mul_left 25 hLL
        have hsecond : 442 * q * L ^ 2 ≤
            442 * ((q + 1) * L ^ 2) := by
          have hq1 : q ≤ q + 1 := by omega
          have hm2 := Nat.mul_le_mul_right (442 * L ^ 2) hq1
          simpa [mul_assoc, mul_comm, mul_left_comm] using hm2
        calc
          25 * L + 442 * q * L ^ 2 ≤
              25 * ((q + 1) * L ^ 2) +
                442 * ((q + 1) * L ^ 2) := Nat.add_le_add hfirst hsecond
          _ = 467 * (q + 1) * L ^ 2 := by ring)))
  have hpPow : p ≤ 2 ^ ((V + 26) * L ^ 2) := by
    have htwoV : 2 ^ V ≤ 2 ^ V := le_rfl
    have hm := mul_le_two_pow_add hFourN htwoV
    dsimp [p]
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by
      have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ (by omega)
      have hLLsq : L ≤ L ^ 2 := by
        simpa [pow_two] using Nat.le_mul_self L
      have hVmul : V ≤ V * L ^ 2 := by
        have hmV := Nat.mul_le_mul_left V hLsq
        simpa using hmV
      calc
        26 * L + V ≤ 26 * L ^ 2 + V * L ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 26 hLLsq) hVmul
        _ = (V + 26) * L ^ 2 := by ring))
  have hBvalPow : Bval ≤ 2 ^ (32 * L) := by
    have hW8 := pow_le_two_pow_mul hWpow 8
    dsimp [Bval]
    exact (mul_le_two_pow_add hnPow hW8).trans
      (pow_le_pow_right₀ (by norm_num) (by dsimp [L]; omega))
  have hMpow : Mmax ≤ 2 ^ (576 * q * L ^ 2) := by
    have hm := pow_le_two_pow_mul hBvalPow (2 * d)
    dsimp [Mmax]
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by
      calc
        32 * L * (2 * d) = 64 * L * d := by ring
        _ ≤ 64 * L * (9 * q * L) :=
          Nat.mul_le_mul_left (64 * L) hd'
        _ = 576 * q * L ^ 2 := by ring))
  have hA : A ≤ 2 ^ (24 * L) := by
    exact (Nat.sub_le _ _).trans (Nat.le_of_lt hDlt) |>.trans hnPow
  have hpM : p * Mmax ≤
      2 ^ (((V + 26) * L ^ 2) + 576 * q * L ^ 2) :=
    mul_le_two_pow_add hpPow hMpow
  have hU1 : A + p * Mmax ≤
      2 ^ (24 * L +
        (((V + 26) * L ^ 2) + 576 * q * L ^ 2) + 1) :=
    add_le_two_pow_add_add_one hA hpM
  have hU2 : A + p * Mmax + X ≤
      2 ^ ((24 * L +
        (((V + 26) * L ^ 2) + 576 * q * L ^ 2) + 1) +
        (467 * (q + 1) * L ^ 2) + 1) :=
    add_le_two_pow_add_add_one hU1 hXpow
  have hUpow : U ≤ 2 ^ (1200 * C ^ 2 * L ^ 2) := by
    have hU3 := add_le_two_pow_add_add_one hU2 hWpow
    let Z0 := C ^ 2 * L ^ 2
    have hCself : C ≤ C ^ 2 := by
      simpa [pow_two] using Nat.le_mul_self C
    have hLL : L ≤ L ^ 2 := by
      simpa [pow_two] using Nat.le_mul_self L
    have hLZ : L ≤ Z0 := by
      dsimp [Z0]
      have hC2 : 1 ≤ C ^ 2 := by exact pow_pos hCpos 2
      exact hLL.trans (by simpa using Nat.mul_le_mul_right (L ^ 2) hC2)
    have hlZ : l ≤ Z0 := (by dsimp [L]; omega : l ≤ L).trans hLZ
    have hqZ : q * L ^ 2 ≤ Z0 := by
      dsimp [Z0]
      apply Nat.mul_le_mul_right
      exact (show q ≤ C by dsimp [C]; omega).trans hCself
    have hq1Z : (q + 1) * L ^ 2 ≤ Z0 := by
      dsimp [Z0]
      apply Nat.mul_le_mul_right
      exact (show q + 1 ≤ C by dsimp [C]; omega).trans hCself
    have hVZ : (V + 26) * L ^ 2 ≤ 13 * Z0 := by
      have hVC : V + 26 ≤ 13 * C := by dsimp [C]; omega
      calc
        (V + 26) * L ^ 2 ≤ (13 * C) * L ^ 2 :=
          Nat.mul_le_mul_right _ hVC
        _ ≤ 13 * (C ^ 2 * L ^ 2) := by
          have := Nat.mul_le_mul_right (13 * L ^ 2) hCself
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        _ = 13 * Z0 := rfl
    have hExp :
        ((24 * L + (((V + 26) * L ^ 2) + 576 * q * L ^ 2) + 1) +
          (467 * (q + 1) * L ^ 2) + 1) + l + 1 ≤ 1200 * Z0 := by
      have hZpos : 1 ≤ Z0 := by
        dsimp [Z0]
        exact mul_pos (pow_pos hCpos 2) (pow_pos hLpos 2)
      have h24 : 24 * L ≤ 24 * Z0 := Nat.mul_le_mul_left 24 hLZ
      have h576 : 576 * q * L ^ 2 ≤ 576 * Z0 := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 576 hqZ
      have h467 : 467 * (q + 1) * L ^ 2 ≤ 467 * Z0 := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 467 hq1Z
      omega
    dsimp [U]
    have hExp' :
        ((24 * L + (((V + 26) * L ^ 2) + 576 * q * L ^ 2) + 1) +
          (467 * (q + 1) * L ^ 2) + 1) + l + 1 ≤
            1200 * C ^ 2 * L ^ 2 := by
      calc
        _ ≤ 1200 * Z0 := hExp
        _ = 1200 * C ^ 2 * L ^ 2 := by dsimp [Z0]; ring
    exact hU3.trans (pow_le_pow_right₀ (by norm_num) hExp')
  have hDmax : Dmax ≤ 400 * (q + 1) ^ 2 * L ^ 2 := by
    have hab : q * L ≤ (q + 1) * L :=
      Nat.mul_le_mul_right L (by omega)
    have hbase : 2 ≤ 2 * ((q + 1) * L) := by
      have : 1 ≤ (q + 1) * L := mul_pos (by omega) hLpos
      omega
    have h18 : 18 * q * L ≤ 18 * (q + 1) * L := by
      have hh := Nat.mul_le_mul_left 18 hab
      simpa [mul_assoc] using hh
    have h2 : 2 ≤ 2 * (q + 1) * L := by
      simpa [mul_assoc] using hbase
    have h2d2 : 2 * d + 2 ≤ 20 * (q + 1) * L := by
      calc
        2 * d + 2 ≤ 18 * q * L + 2 := by
          have hh := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd') 2
          calc
            2 * d + 2 ≤ 2 * (9 * q * L) + 2 := hh
            _ = 18 * q * L + 2 := by ring
        _ ≤ 18 * (q + 1) * L + 2 * (q + 1) * L :=
          Nat.add_le_add h18 h2
        _ = 20 * (q + 1) * L := by ring
    have h2d1 : 2 * d + 1 ≤ 20 * (q + 1) * L := by omega
    dsimp [Dmax]
    calc
      (2 * d + 1) * (2 * d + 2) ≤
          (20 * (q + 1) * L) * (20 * (q + 1) * L) :=
        Nat.mul_le_mul h2d1 h2d2
      _ = 400 * (q + 1) ^ 2 * L ^ 2 := by ring
  have hDpow : Dmax ≤ 2 ^ (800 * C ^ 2 * L ^ 2) := by
    have hraw := nat_le_two_pow_two_mul Dmax
    have hqC : q + 1 ≤ C := by dsimp [C]; omega
    have hsq : (q + 1) ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hqC 2
    have hbound : 2 * Dmax ≤ 800 * C ^ 2 * L ^ 2 := calc
      2 * Dmax ≤ 2 * (400 * (q + 1) ^ 2 * L ^ 2) :=
        Nat.mul_le_mul_left 2 hDmax
      _ ≤ 2 * (400 * C ^ 2 * L ^ 2) := by gcongr
      _ = 800 * C ^ 2 * L ^ 2 := by ring
    exact hraw.trans (pow_le_pow_right₀ (by norm_num) hbound)
  have h12 : 12 ≤ 2 ^ 4 := by norm_num
  have hVaffPow : Vaff ≤ 2 ^ (850 * C ^ 2 * L ^ 2) := by
    have h1 := mul_le_two_pow_add h12 hpPow
    have h2 := mul_le_two_pow_add h1 hDpow
    have h3 := mul_le_two_pow_add h2 hWpow
    have hCL : C * L ^ 2 ≤ C ^ 2 * L ^ 2 := by
      have hc2 : C ≤ C ^ 2 := by simpa [pow_two] using Nat.le_mul_self C
      exact Nat.mul_le_mul_right (L ^ 2) hc2
    have hLCL : L ≤ C ^ 2 * L ^ 2 := by
      have hLL : L ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_self L
      have hC2 : 1 ≤ C ^ 2 := by exact pow_pos hCpos 2
      exact hLL.trans (by simpa using Nat.mul_le_mul_right (L ^ 2) hC2)
    have hVC : V + 26 ≤ 13 * C := by dsimp [C]; omega
    have hvterm : (V + 26) * L ^ 2 ≤ 13 * (C ^ 2 * L ^ 2) := by
      calc
        _ ≤ (13 * C) * L ^ 2 := Nat.mul_le_mul_right _ hVC
        _ ≤ 13 * (C ^ 2 * L ^ 2) := by
          simpa [mul_assoc] using Nat.mul_le_mul_left 13 hCL
    have hexp : 4 + (V + 26) * L ^ 2 +
        800 * C ^ 2 * L ^ 2 + l ≤ 850 * C ^ 2 * L ^ 2 := by
      let Z0 := C ^ 2 * L ^ 2
      have hZpos : 1 ≤ Z0 := by
        dsimp [Z0]
        exact mul_pos (pow_pos hCpos 2) (pow_pos hLpos 2)
      have hl : l ≤ Z0 := by
        dsimp [Z0]
        exact (by dsimp [L]; omega : l ≤ L).trans hLCL
      have h4 : 4 ≤ 4 * Z0 := Nat.mul_le_mul_left 4 hZpos
      have hv : (V + 26) * L ^ 2 ≤ 13 * Z0 := by
        simpa [Z0] using hvterm
      calc
        4 + (V + 26) * L ^ 2 + 800 * C ^ 2 * L ^ 2 + l ≤
            4 * Z0 + 13 * Z0 + 800 * Z0 + Z0 := by
          dsimp [Z0] at *
          have h800 : 800 * C ^ 2 * L ^ 2 ≤ 800 * Z0 := by
            dsimp [Z0]
            simp [mul_assoc]
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add h4 hv) h800) hl
        _ = 818 * Z0 := by ring
        _ ≤ 850 * Z0 := Nat.mul_le_mul_right Z0 (by norm_num)
        _ = 850 * C ^ 2 * L ^ 2 := by dsimp [Z0]; ring
    dsimp [Vaff]
    exact h3.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hGpow : G ≤ 2 ^ (52 * q * L) := by
    have hh := hG'.trans (nat_le_two_pow_two_mul (26 * q * L))
    have heq : 2 * (26 * q * L) = 52 * q * L := by ring
    rw [heq] at hh
    exact hh
  have hqLZ : q * L ≤ C ^ 2 * L ^ 2 := by
    have hqC2 : q ≤ C ^ 2 := by
      exact (show q ≤ C by dsimp [C]; omega).trans
        (by simpa [pow_two] using Nat.le_mul_self C)
    have hLL : L ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_self L
    exact Nat.mul_le_mul hqC2 hLL
  have hVG : Vaff * G ≤
      2 ^ (902 * C ^ 2 * L ^ 2) := by
    have hm := mul_le_two_pow_add hVaffPow hGpow
    have hexp : 850 * C ^ 2 * L ^ 2 + 52 * q * L ≤
        902 * C ^ 2 * L ^ 2 := by
      calc
        _ ≤ 850 * C ^ 2 * L ^ 2 +
            52 * (C ^ 2 * L ^ 2) := by
          simpa [mul_assoc] using
            Nat.add_le_add_left (Nat.mul_le_mul_left 52 hqLZ)
              (850 * C ^ 2 * L ^ 2)
        _ = 902 * C ^ 2 * L ^ 2 := by ring
    exact hm.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hqPow : q ≤ 2 ^ (2 * q) := nat_le_two_pow_two_mul q
  have hVq : Vaff * q ≤ 2 ^ (852 * C ^ 2 * L ^ 2) := by
    have hm := mul_le_two_pow_add hVaffPow hqPow
    have hqZ : q ≤ C ^ 2 * L ^ 2 := by
      calc
        q ≤ q * L := Nat.le_mul_of_pos_right q hLpos
        _ ≤ C ^ 2 * L ^ 2 := hqLZ
    have hexp : 850 * C ^ 2 * L ^ 2 + 2 * q ≤
        852 * C ^ 2 * L ^ 2 := by
      calc
        _ ≤ 850 * C ^ 2 * L ^ 2 +
            2 * (C ^ 2 * L ^ 2) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hqZ) _
        _ = 852 * C ^ 2 * L ^ 2 := by ring
    exact hm.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hZpos : 1 ≤ C ^ 2 * L ^ 2 :=
    mul_pos (pow_pos hCpos 2) (pow_pos hLpos 2)
  have hA0 : A₀ ≤ 2 ^ (2103 * C ^ 2 * L ^ 2) := by
    dsimp [A₀]
    have hexp : 1200 * C ^ 2 * L ^ 2 +
        902 * C ^ 2 * L ^ 2 + 1 ≤ 2103 * C ^ 2 * L ^ 2 := by
      calc
        _ ≤ 1200 * C ^ 2 * L ^ 2 +
            902 * C ^ 2 * L ^ 2 + C ^ 2 * L ^ 2 := by gcongr
        _ = _ := by ring
    exact (add_le_two_pow_add_add_one hUpow hVG).trans
      (pow_le_pow_right₀ (by norm_num) hexp)
  have hA0B0 : A₀ + B₀ ≤
      2 ^ (2956 * C ^ 2 * L ^ 2) := by
    dsimp [B₀]
    have hexp : 2103 * C ^ 2 * L ^ 2 +
        852 * C ^ 2 * L ^ 2 + 1 ≤ 2956 * C ^ 2 * L ^ 2 := by
      calc
        _ ≤ 2103 * C ^ 2 * L ^ 2 +
            852 * C ^ 2 * L ^ 2 + C ^ 2 * L ^ 2 := by gcongr
        _ = _ := by ring
    exact (add_le_two_pow_add_add_one hA0 hVq).trans
      (pow_le_pow_right₀ (by norm_num) hexp)
  have hNpow : N ≤ 2 ^ E := by
    have h1 : (1 : ℕ) ≤ 2 ^ 0 := by norm_num
    have hs := add_le_two_pow_add_add_one hA0B0 h1
    have hexp : 2956 * C ^ 2 * L ^ 2 + 0 + 1 ≤
        10000 * C ^ 2 * L ^ 2 := by
      calc
        2956 * C ^ 2 * L ^ 2 + 0 + 1 =
            2956 * (C ^ 2 * L ^ 2) + 1 := by ring
        _ ≤ 2956 * (C ^ 2 * L ^ 2) + (C ^ 2 * L ^ 2) :=
          Nat.add_le_add_left hZpos _
        _ = 2957 * (C ^ 2 * L ^ 2) := by ring
        _ ≤ 10000 * (C ^ 2 * L ^ 2) :=
          Nat.mul_le_mul_right _ (by norm_num)
        _ = 10000 * C ^ 2 * L ^ 2 := by ring
    dsimp [N, E]
    exact hs.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hclogN : Nat.clog 2 N ≤ E :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hNpow
  have hH : G + q * (4 * Nat.clog 2 N + 4) ≤
      50000 * C ^ 3 * L ^ 2 := by
    let Z3 := C ^ 3 * L ^ 2
    have hqC : q ≤ C := by dsimp [C]; omega
    have hC3 : C ^ 2 ≤ C ^ 3 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right (C ^ 2) hCpos
    have hqLZ3 : q * L ≤ Z3 := by
      calc
        q * L ≤ C * L := Nat.mul_le_mul_right L hqC
        _ ≤ C ^ 3 * L ^ 2 := Nat.mul_le_mul
          (by
            calc
              C ≤ C ^ 2 := by simpa [pow_two] using Nat.le_mul_self C
              _ ≤ C ^ 3 := hC3)
          (by simpa [pow_two] using Nat.le_mul_self L)
        _ = Z3 := rfl
    have hqE : q * E ≤ 10000 * Z3 := by
      have hh := Nat.mul_le_mul_right (C ^ 2 * L ^ 2) hqC
      dsimp [E, Z3]
      calc
        q * (10000 * C ^ 2 * L ^ 2) =
            10000 * (q * (C ^ 2 * L ^ 2)) := by ring
        _ ≤ 10000 * (C * (C ^ 2 * L ^ 2)) :=
          Nat.mul_le_mul_left 10000 (by
            simpa [mul_assoc] using hh)
        _ = 10000 * (C ^ 3 * L ^ 2) := by ring
    have hqZ3 : q ≤ Z3 := by
      calc
        q ≤ q * L := Nat.le_mul_of_pos_right q hLpos
        _ ≤ Z3 := hqLZ3
    have hGZ : G ≤ 26 * Z3 := by
      have hh := Nat.mul_le_mul_left 26 hqLZ3
      exact hG'.trans (by simpa [mul_assoc] using hh)
    have hsecond : q * (4 * Nat.clog 2 N + 4) ≤
        4 * (q * E) + 4 * q := by
      have hh := Nat.mul_le_mul_left 4 hclogN
      calc
        q * (4 * Nat.clog 2 N + 4) ≤ q * (4 * E + 4) := by gcongr
        _ = 4 * (q * E) + 4 * q := by ring
    calc
      _ ≤ 26 * Z3 + (4 * (q * E) + 4 * q) :=
        Nat.add_le_add hGZ hsecond
      _ ≤ 26 * Z3 + 4 * (10000 * Z3) + 4 * Z3 := by
        have he : 4 * (q * E) ≤ 4 * (10000 * Z3) :=
          Nat.mul_le_mul_left 4 hqE
        have hq' : 4 * q ≤ 4 * Z3 := Nat.mul_le_mul_left 4 hqZ3
        omega
      _ = 40030 * Z3 := by ring
      _ ≤ 50000 * Z3 := Nat.mul_le_mul_right Z3 (by norm_num)
      _ = 50000 * C ^ 3 * L ^ 2 := by dsimp [Z3]; ring
  simpa [reverseWindowLogCutoffPosition, W, l, L, C, d, Bval,
    A, p, Dmax, Mmax, U, Vaff, A₀, B₀, N] using hH

/-- The binary window length squared is at most linear in the window radius. -/
theorem clog_twoWindow_add_one_sq_le (w : ℕ) :
    (Nat.clog 2 (2 * w + 1) + 1) ^ 2 ≤ 25 * (w + 1) := by
  let s := Nat.sqrt w
  let x := s + 1
  have hwlt : w < x ^ 2 := by
    simpa [x, pow_two] using Nat.lt_succ_sqrt w
  have hW : 2 * w + 1 ≤ 2 * x ^ 2 + 1 := by omega
  have hpow : 2 * x ^ 2 + 1 ≤ 2 ^ (2 * x) := by
    simpa using Nat.two_mul_sq_add_one_le_two_pow_two_mul x
  have hclog : Nat.clog 2 (2 * w + 1) ≤ 2 * x :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (hW.trans hpow)
  have hsSq : s ^ 2 ≤ w := by
    simpa [pow_two] using Nat.sqrt_le w
  have hs : s ≤ w := Nat.sqrt_le_self w
  calc
    (Nat.clog 2 (2 * w + 1) + 1) ^ 2 ≤ (2 * x + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hclog 1) 2
    _ ≤ 25 * (w + 1) := by
      dsimp [x]
      nlinarith

/-- Consequently the target-specific reverse cutoff is bounded linearly in
`w`, with a bound depending only on the ratio block and 2-adic ceiling. -/
theorem reverseWindowLogCutoffPosition_le_linearWindowBound
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (q K G w Dtarget X V : ℕ) (hq : (2 : ℝ) ≤ c ^ q)
    (hDlt : Dtarget < n K)
    (hn : n K ≤ (4 * (2 * w + 1)) ^ 8)
    (hG : G ≤ K + q * (8 * Nat.clog 2 (2 * w + 1) + 1))
    (hd : (laterPositionRange K G).card ≤
      q * (8 * Nat.clog 2 (2 * w + 1) + 1))
    (hX : X < (2 * n K) * sharpPrefixPeriod n K) :
    reverseWindowLogCutoffPosition
      n K G (n K * (2 * w + 1) ^ 8) w Dtarget X V q ≤
      1250000 * (q + V + 2) ^ 3 * (w + 1) := by
  have hbin := reverseWindowLogCutoffPosition_le_binaryWindowBound
    n hpos hmono c hc hratio q K G w Dtarget X V hq hDlt hn hG hd hX
  calc
    _ ≤ 50000 * (q + V + 2) ^ 3 *
        (Nat.clog 2 (2 * w + 1) + 1) ^ 2 := hbin
    _ ≤ 50000 * (q + V + 2) ^ 3 * (25 * (w + 1)) := by
      gcongr
      exact clog_twoWindow_add_one_sq_le w
    _ = 1250000 * (q + V + 2) ^ 3 * (w + 1) := by ring

end Research

/-!
# Asymptotic density and norm estimates for reverse windows
-/

namespace Research


open Filter Topology Real goldenRatio

/-- Deterministic linear upper bound for every favorable reverse cutoff. -/
def reverseWindowLinearBound (q V w : ℕ) : ℕ :=
  1250000 * (q + V + 2) ^ 3 * (w + 1)

/-- One golden factor per radius beats the principal cap at the linear reverse
cutoff bound. -/
theorem tendsto_reverseWindowLinearBound_tailCap (q V : ℕ) :
    Tendsto (fun w : ℕ =>
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)))
      atTop (𝓝 0) := by
  let r : ℝ := φ⁻¹
  let A : ℝ := (1250000 * (q + V + 2) ^ 3 : ℕ)
  let C : ℝ := 4 * cutoffTailLinearConstant * A * r⁻¹
  let g : ℕ → ℝ := fun w => C * ((w + 1 : ℕ) : ℝ) * r ^ (w + 1)
  have hrpos : 0 < r := by dsimp [r]; exact inv_pos.mpr Real.goldenRatio_pos
  have hr0 : 0 ≤ r := hrpos.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hg : Tendsto g atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst := hshift.const_mul C
    simpa [g, mul_assoc] using hconst
  apply squeeze_zero
  · intro w
    have ht := cutoffTailCap_nonneg (reverseWindowLinearBound q V w)
    positivity
  · intro w
    have hcap := cutoffTailCap_le_linear (reverseWindowLinearBound q V w)
    have hbound : ((reverseWindowLinearBound q V w : ℕ) : ℝ) + 1 ≤
        2 * A * ((w + 1 : ℕ) : ℝ) := by
      have hAnat : 1 ≤ 1250000 * (q + V + 2) ^ 3 := by
        have hp : 1 ≤ (q + V + 2) ^ 3 := one_le_pow₀ (by omega)
        exact hp.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      have hA : (1 : ℝ) ≤ A := by
        dsimp [A]
        exact_mod_cast hAnat
      have hw : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le w)
      have hAw : (1 : ℝ) ≤ A * ((w + 1 : ℕ) : ℝ) := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ A * ((w + 1 : ℕ) : ℝ) :=
            mul_le_mul hA hw (by norm_num) (le_trans (by norm_num) hA)
      have heq : ((reverseWindowLinearBound q V w : ℕ) : ℝ) =
          A * ((w + 1 : ℕ) : ℝ) := by
        dsimp [reverseWindowLinearBound, A]
        push_cast
        ring
      rw [heq]
      linarith
    have hlinear : cutoffTailCap (reverseWindowLinearBound q V w) ≤
        2 * cutoffTailLinearConstant * A * ((w + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ cutoffTailLinearConstant *
            (((reverseWindowLinearBound q V w : ℕ) : ℝ) + 1) := hcap
        _ ≤ cutoffTailLinearConstant *
            (2 * A * ((w + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound cutoffTailLinearConstant_nonneg
        _ = _ := by ring
    calc
      r ^ w * (2 * cutoffTailCap (reverseWindowLinearBound q V w)) ≤
          r ^ w * (2 * (2 * cutoffTailLinearConstant * A *
            ((w + 1 : ℕ) : ℝ))) := by gcongr
      _ = g w := by
        dsimp [g, C]
        rw [pow_succ]
        field_simp [hrpos.ne']
        ring
  · exact hg

/-- The same linear cutoff is beaten after multiplying principal and conjugate
caps. -/
theorem tendsto_reverseWindowLinearBound_normProduct
    (q V : ℕ) (T : ℝ) :
    Tendsto (fun w : ℕ =>
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
        (2 * cutoffConjugateCap T (reverseWindowLinearBound q V w)))
      atTop (𝓝 0) := by
  let r : ℝ := φ⁻¹
  let A : ℝ := (1250000 * (q + V + 2) ^ 3 : ℕ)
  let C : ℝ := 16 * cutoffTailLinearConstant *
    cutoffConjugateLinearConstant T * A ^ 2 * r⁻¹
  let g : ℕ → ℝ := fun w =>
    C * ((w + 1 : ℕ) : ℝ) ^ 2 * r ^ (w + 1)
  have hrpos : 0 < r := by dsimp [r]; exact inv_pos.mpr Real.goldenRatio_pos
  have hr0 : 0 ≤ r := hrpos.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hg : Tendsto g atTop (𝓝 0) := by
    have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
    have hshift := hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst := hshift.const_mul C
    simpa [g, mul_assoc] using hconst
  apply squeeze_zero
  · intro w
    have ht := cutoffTailCap_nonneg (reverseWindowLinearBound q V w)
    have hc := cutoffConjugateCap_nonneg T (reverseWindowLinearBound q V w)
    positivity
  · intro w
    have ht := cutoffTailCap_le_linear (reverseWindowLinearBound q V w)
    have hc := cutoffConjugateCap_le_linear T
      (reverseWindowLinearBound q V w)
    have hbound : ((reverseWindowLinearBound q V w : ℕ) : ℝ) + 1 ≤
        2 * A * ((w + 1 : ℕ) : ℝ) := by
      have hAnat : 1 ≤ 1250000 * (q + V + 2) ^ 3 := by
        have hp : 1 ≤ (q + V + 2) ^ 3 := one_le_pow₀ (by omega)
        exact hp.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      have hA : (1 : ℝ) ≤ A := by
        dsimp [A]
        exact_mod_cast hAnat
      have hw : (1 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le w)
      have hAw : (1 : ℝ) ≤ A * ((w + 1 : ℕ) : ℝ) := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ A * ((w + 1 : ℕ) : ℝ) :=
            mul_le_mul hA hw (by norm_num) (le_trans (by norm_num) hA)
      have heq : ((reverseWindowLinearBound q V w : ℕ) : ℝ) =
          A * ((w + 1 : ℕ) : ℝ) := by
        dsimp [reverseWindowLinearBound, A]
        push_cast
        ring
      rw [heq]
      linarith
    have ht' : cutoffTailCap (reverseWindowLinearBound q V w) ≤
        2 * cutoffTailLinearConstant * A * ((w + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ cutoffTailLinearConstant *
            (((reverseWindowLinearBound q V w : ℕ) : ℝ) + 1) := ht
        _ ≤ cutoffTailLinearConstant *
            (2 * A * ((w + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound cutoffTailLinearConstant_nonneg
        _ = _ := by ring
    have hc' : cutoffConjugateCap T (reverseWindowLinearBound q V w) ≤
        2 * cutoffConjugateLinearConstant T * A *
          ((w + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ cutoffConjugateLinearConstant T *
            (((reverseWindowLinearBound q V w : ℕ) : ℝ) + 1) := hc
        _ ≤ cutoffConjugateLinearConstant T *
            (2 * A * ((w + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound
            (cutoffConjugateLinearConstant_nonneg T)
        _ = _ := by ring
    have ht0 := cutoffTailCap_nonneg (reverseWindowLinearBound q V w)
    have hc0 := cutoffConjugateCap_nonneg T (reverseWindowLinearBound q V w)
    have htU : 0 ≤ 2 * cutoffTailLinearConstant * A *
        ((w + 1 : ℕ) : ℝ) := ht0.trans ht'
    have hcU : 0 ≤ 2 * cutoffConjugateLinearConstant T * A *
        ((w + 1 : ℕ) : ℝ) := hc0.trans hc'
    calc
      r ^ w * (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
          (2 * cutoffConjugateCap T (reverseWindowLinearBound q V w)) ≤
        r ^ w * (2 * (2 * cutoffTailLinearConstant * A *
          ((w + 1 : ℕ) : ℝ))) *
          (2 * (2 * cutoffConjugateLinearConstant T * A *
            ((w + 1 : ℕ) : ℝ))) := by gcongr
      _ = g w := by
        dsimp [g, C]
        rw [pow_succ]
        field_simp [hrpos.ne']
        ring
  · exact hg

/-- The center-density factor at the logarithmic threshold is linear in the
radius. -/
theorem reverseWindow_Dmax_le_linear
    (q w d : ℕ)
    (hd : d ≤ q * (8 * Nat.clog 2 (2 * w + 1) + 1)) :
    (2 * d + 1) * (2 * d + 2) ≤
      10000 * (q + 1) ^ 2 * (w + 1) := by
  let l := Nat.clog 2 (2 * w + 1)
  let L := l + 1
  have hqpos : q * (8 * l + 1) ≤ 9 * q * L := by
    calc
      _ ≤ q * (9 * L) := by
        apply Nat.mul_le_mul_left
        dsimp [L]
        omega
      _ = _ := by ring
  have hd0 : d ≤ q * (8 * l + 1) := by simpa [l] using hd
  have hd' : d ≤ 9 * q * L := hd0.trans hqpos
  have hab : q * L ≤ (q + 1) * L := Nat.mul_le_mul_right L (by omega)
  have hbase : 2 ≤ 2 * ((q + 1) * L) := by
    have : 0 < (q + 1) * L := mul_pos (by omega) (by dsimp [L]; omega)
    omega
  have h18 : 18 * q * L ≤ 18 * (q + 1) * L := by
    simpa [mul_assoc] using Nat.mul_le_mul_left 18 hab
  have h2 : 2 ≤ 2 * (q + 1) * L := by simpa [mul_assoc] using hbase
  have h2d2 : 2 * d + 2 ≤ 20 * (q + 1) * L := by
    calc
      2 * d + 2 ≤ 18 * q * L + 2 := by
        have hh := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd') 2
        calc
          _ ≤ 2 * (9 * q * L) + 2 := hh
          _ = 18 * q * L + 2 := by ring
      _ ≤ 18 * (q + 1) * L + 2 * (q + 1) * L :=
        Nat.add_le_add h18 h2
      _ = _ := by ring
  have h2d1 : 2 * d + 1 ≤ 20 * (q + 1) * L := by omega
  have hprod : (2 * d + 1) * (2 * d + 2) ≤
      400 * (q + 1) ^ 2 * L ^ 2 := by
    calc
      _ ≤ (20 * (q + 1) * L) * (20 * (q + 1) * L) :=
        Nat.mul_le_mul h2d1 h2d2
      _ = _ := by ring
  calc
    _ ≤ 400 * (q + 1) ^ 2 * L ^ 2 := hprod
    _ ≤ 400 * (q + 1) ^ 2 * (25 * (w + 1)) := by
      gcongr
      simpa [l, L] using clog_twoWindow_add_one_sq_le w
    _ = 10000 * (q + 1) ^ 2 * (w + 1) := by ring

/-- A one-over-radius majorant for every favorable reverse density. -/
noncomputable def reverseWindowDensityMajorantConstant
    (c : ℝ) (q V : ℕ) : ℝ :=
  let CD : ℝ := 10000 * (q + 1) ^ 2
  let AH : ℝ := 1250000 * (q + V + 2) ^ 3
  let scale : ℝ := 4 * 2 ^ V
  2 * CD * (12 + 2 * scale) * (c⁻¹ * (1 - c⁻¹)⁻¹) +
    2 * CD * AH +
    8 * CD * scale * (1 - c⁻¹)⁻¹

/-- The density majorant tends to zero. -/
theorem tendsto_reverseWindowDensityMajorant (c : ℝ) (q V : ℕ) :
    Tendsto (fun w : ℕ =>
      reverseWindowDensityMajorantConstant c q V * (w : ℝ)⁻¹)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun w : ℕ => (w : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa using hinv.const_mul (reverseWindowDensityMajorantConstant c q V)

/-- Every target satisfying the displayed eighth-power, threshold, position,
and cutoff bounds satisfies the reverse density inequality for all sufficiently
large radii. -/
theorem eventually_reverseWindow_density
    (c : ℝ) (hc : 1 < c) (q V : ℕ) :
    ∀ᶠ w : ℕ in atTop, 0 < w ∧
      ∀ nval nG d H : ℕ,
        w ^ 8 ≤ nval →
        nval * (2 * w + 1) ^ 8 < nG →
        d ≤ q * (8 * Nat.clog 2 (2 * w + 1) + 1) →
        H ≤ reverseWindowLinearBound q V w →
        let W : ℕ := 2 * w + 1
        let p : ℕ := (4 * nval) * 2 ^ V
        let Z : ℕ := (4 * 2 ^ V) * w
        let Dmax : ℕ := (2 * d + 1) * (2 * d + 2)
        let Bexc : ℕ := (w + 1) ^ 3
        (Dmax : ℝ) *
          (((4 * W + 2 * Z : ℕ) : ℝ) *
              (c⁻¹ * (1 - c⁻¹)⁻¹ * (nval : ℝ)⁻¹) +
            2 * (H : ℝ) / (Bexc : ℝ) +
            4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (nG : ℝ)⁻¹)) < 1 := by
  have hden : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  let Cmaj := reverseWindowDensityMajorantConstant c q V
  have htend := tendsto_reverseWindowDensityMajorant c q V
  have hevent : ∀ᶠ w : ℕ in atTop, Cmaj * (w : ℝ)⁻¹ < 1 :=
    htend.eventually_lt_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hevent] with w hw hmajor
  refine ⟨by omega, ?_⟩
  intro nval nG d H hnval hnG hd hH
  let W : ℕ := 2 * w + 1
  let p : ℕ := (4 * nval) * 2 ^ V
  let scale : ℕ := 4 * 2 ^ V
  let Z : ℕ := scale * w
  let Dmax : ℕ := (2 * d + 1) * (2 * d + 2)
  let Bexc : ℕ := (w + 1) ^ 3
  let CD : ℝ := 10000 * (q + 1) ^ 2
  let AH : ℝ := 1250000 * (q + V + 2) ^ 3
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hW : W ≤ 3 * w := by dsimp [W]; omega
  have hWlower : w ≤ W := by dsimp [W]; omega
  have hDnat : Dmax ≤ 10000 * (q + 1) ^ 2 * (w + 1) := by
    dsimp [Dmax]
    exact reverseWindow_Dmax_le_linear q w d hd
  have hDreal : (Dmax : ℝ) ≤ CD * (((w + 1 : ℕ) : ℝ)) := by
    dsimp [CD]
    exact_mod_cast hDnat
  have hDtwo : (Dmax : ℝ) ≤ 2 * CD * (w : ℝ) := by
    have hwadd : ((w + 1 : ℕ) : ℝ) ≤ 2 * (w : ℝ) := by
      exact_mod_cast (by omega : w + 1 ≤ 2 * w)
    calc
      (Dmax : ℝ) ≤ CD * ((w + 1 : ℕ) : ℝ) := hDreal
      _ ≤ CD * (2 * (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hwadd (by dsimp [CD]; positivity)
      _ = 2 * CD * (w : ℝ) := by ring
  have hHreal : (H : ℝ) ≤ AH * (((w + 1 : ℕ) : ℝ)) := by
    dsimp [AH, reverseWindowLinearBound] at *
    exact_mod_cast hH
  have hnvalR : (w : ℝ) ^ 8 ≤ (nval : ℝ) := by exact_mod_cast hnval
  have hnvalPos : (0 : ℝ) < nval :=
    lt_of_lt_of_le (pow_pos hwR 8) hnvalR
  have hnGR : (nval : ℝ) * (W : ℝ) ^ 8 < (nG : ℝ) := by
    exact_mod_cast (by simpa [W] using hnG)
  have hscaleR : (scale : ℝ) = 4 * (2 : ℝ) ^ V := by
    dsimp [scale]
    push_cast
    ring
  have hpR : (p : ℝ) = (scale : ℝ) * (nval : ℝ) := by
    dsimp [p, scale]
    push_cast
    ring
  have hZr : (Z : ℝ) = (scale : ℝ) * (w : ℝ) := by
    dsimp [Z]
    push_cast
    ring
  have hcoeff : ((4 * W + 2 * Z : ℕ) : ℝ) ≤
      (12 + 2 * (scale : ℝ)) * (w : ℝ) := by
    push_cast
    rw [hZr]
    have hWR : (W : ℝ) ≤ 3 * (w : ℝ) := by exact_mod_cast hW
    nlinarith
  have hnvalInv : (nval : ℝ)⁻¹ ≤ ((w : ℝ) ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos hwR 8) hnvalR
  have hterm1 : (Dmax : ℝ) *
      (((4 * W + 2 * Z : ℕ) : ℝ) *
        (c⁻¹ * (1 - c⁻¹)⁻¹ * (nval : ℝ)⁻¹)) ≤
      (2 * CD * (12 + 2 * (scale : ℝ)) *
        (c⁻¹ * (1 - c⁻¹)⁻¹)) * (w : ℝ)⁻¹ := by
    let tail : ℝ := c⁻¹ * (1 - c⁻¹)⁻¹
    have htail : 0 ≤ tail := by dsimp [tail]; positivity
    have hpair : (Dmax : ℝ) * ((4 * W + 2 * Z : ℕ) : ℝ) ≤
        (2 * CD * (w : ℝ)) *
          ((12 + 2 * (scale : ℝ)) * (w : ℝ)) :=
      mul_le_mul hDtwo hcoeff (by positivity) (by positivity)
    have hpairTail := mul_le_mul_of_nonneg_right hpair htail
    have hprod :
        ((Dmax : ℝ) * ((4 * W + 2 * Z : ℕ) : ℝ) * tail) *
            (nval : ℝ)⁻¹ ≤
          (((2 * CD * (w : ℝ)) *
              ((12 + 2 * (scale : ℝ)) * (w : ℝ))) * tail) *
            ((w : ℝ) ^ 8)⁻¹ :=
      mul_le_mul hpairTail hnvalInv (by positivity) (by positivity)
    have hi : (w : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hwR).mpr hwOne
    have hp : ((w : ℝ)⁻¹) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) hi
    have hfac : 0 ≤
        (2 * CD * (12 + 2 * (scale : ℝ)) * tail) * (w : ℝ)⁻¹ := by
      positivity
    calc
      _ = ((Dmax : ℝ) * ((4 * W + 2 * Z : ℕ) : ℝ) * tail) *
          (nval : ℝ)⁻¹ := by dsimp [tail]; ring
      _ ≤ (((2 * CD * (w : ℝ)) *
              ((12 + 2 * (scale : ℝ)) * (w : ℝ))) * tail) *
            ((w : ℝ) ^ 8)⁻¹ := hprod
      _ = (2 * CD * (12 + 2 * (scale : ℝ)) * tail) *
          (w : ℝ)⁻¹ * ((w : ℝ)⁻¹) ^ 5 := by
        field_simp [hwR.ne']
      _ ≤ (2 * CD * (12 + 2 * (scale : ℝ)) * tail) *
          (w : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hp hfac
      _ = _ := by dsimp [tail]; ring
  have hBexcR : (Bexc : ℝ) = (((w + 1 : ℕ) : ℝ)) ^ 3 := by
    dsimp [Bexc]
    push_cast
    rfl
  have hterm2 : (Dmax : ℝ) *
      (2 * (H : ℝ) / (Bexc : ℝ)) ≤
      (2 * CD * AH) * (w : ℝ)⁻¹ := by
    have hwaddPos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
    have hwCastLe : (w : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show w ≤ w + 1 by omega)
    have hwInv : ((w + 1 : ℕ) : ℝ)⁻¹ ≤ (w : ℝ)⁻¹ :=
      inv_anti₀ hwR hwCastLe
    have hDH : (Dmax : ℝ) * (H : ℝ) ≤
        (CD * ((w + 1 : ℕ) : ℝ)) *
          (AH * ((w + 1 : ℕ) : ℝ)) :=
      mul_le_mul hDreal hHreal (by positivity) (by positivity)
    have htwoDH := mul_le_mul_of_nonneg_left hDH (by norm_num : (0 : ℝ) ≤ 2)
    have hwithInv := mul_le_mul_of_nonneg_right htwoDH
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (Bexc : ℝ)))
    calc
      _ = (2 * ((Dmax : ℝ) * (H : ℝ))) * (Bexc : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ (2 * ((CD * ((w + 1 : ℕ) : ℝ)) *
          (AH * ((w + 1 : ℕ) : ℝ)))) * (Bexc : ℝ)⁻¹ := hwithInv
      _ = (2 * CD * AH) * (((w + 1 : ℕ) : ℝ))⁻¹ := by
        rw [hBexcR]
        field_simp [hwaddPos.ne']
      _ ≤ (2 * CD * AH) * (w : ℝ)⁻¹ := by
        exact mul_le_mul_of_nonneg_left hwInv (by positivity)
  have hpRatio : (p : ℝ) * (nG : ℝ)⁻¹ ≤
      (scale : ℝ) * ((W : ℝ) ^ 8)⁻¹ := by
    rw [hpR]
    have hprodPos : 0 < (nval : ℝ) * (W : ℝ) ^ 8 :=
      mul_pos hnvalPos (pow_pos (by positivity) 8)
    have hinv : (nG : ℝ)⁻¹ ≤
        ((nval : ℝ) * (W : ℝ) ^ 8)⁻¹ :=
      inv_anti₀ hprodPos hnGR.le
    calc
      (scale : ℝ) * (nval : ℝ) * (nG : ℝ)⁻¹ ≤
          (scale : ℝ) * (nval : ℝ) *
            ((nval : ℝ) * (W : ℝ) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (scale : ℝ) * ((W : ℝ) ^ 8)⁻¹ := by
        field_simp [hnvalPos.ne']
  have hpowW : (w : ℝ) ^ 8 ≤ (W : ℝ) ^ 8 := by
    have hwCast : (w : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWlower
    exact pow_le_pow_left₀ (by positivity) hwCast 8
  have hWinv : ((W : ℝ) ^ 8)⁻¹ ≤ ((w : ℝ) ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos hwR 8) hpowW
  have hterm3 : (Dmax : ℝ) *
      (4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (nG : ℝ)⁻¹)) ≤
      (8 * CD * (scale : ℝ) * (1 - c⁻¹)⁻¹) * (w : ℝ)⁻¹ := by
    let u : ℝ := (1 - c⁻¹)⁻¹
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hpair : (Dmax : ℝ) * ((p : ℝ) * (nG : ℝ)⁻¹) ≤
        (2 * CD * (w : ℝ)) *
          ((scale : ℝ) * ((W : ℝ) ^ 8)⁻¹) :=
      mul_le_mul hDtwo hpRatio (by positivity) (by positivity)
    have hpair' : (Dmax : ℝ) * ((p : ℝ) * (nG : ℝ)⁻¹) ≤
        (2 * CD * (w : ℝ)) *
          ((scale : ℝ) * ((w : ℝ) ^ 8)⁻¹) := by
      refine hpair.trans ?_
      gcongr
    have hscaled := mul_le_mul_of_nonneg_left hpair'
      (show 0 ≤ 4 * u by positivity)
    have hi : (w : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hwR).mpr hwOne
    have hpw : ((w : ℝ)⁻¹) ^ 6 ≤ 1 := pow_le_one₀ (by positivity) hi
    have hfac : 0 ≤
        (8 * CD * (scale : ℝ) * u) * (w : ℝ)⁻¹ := by positivity
    calc
      _ = (4 * u) * ((Dmax : ℝ) *
          ((p : ℝ) * (nG : ℝ)⁻¹)) := by dsimp [u]; ring
      _ ≤ (4 * u) * ((2 * CD * (w : ℝ)) *
          ((scale : ℝ) * ((w : ℝ) ^ 8)⁻¹)) := hscaled
      _ = (8 * CD * (scale : ℝ) * u) *
          (w : ℝ)⁻¹ * ((w : ℝ)⁻¹) ^ 6 := by
        field_simp [hwR.ne']
        ring
      _ ≤ (8 * CD * (scale : ℝ) * u) *
          (w : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hpw hfac
      _ = _ := by dsimp [u]; ring
  have hsum : (Dmax : ℝ) *
      (((4 * W + 2 * Z : ℕ) : ℝ) *
          (c⁻¹ * (1 - c⁻¹)⁻¹ * (nval : ℝ)⁻¹) +
        2 * (H : ℝ) / (Bexc : ℝ) +
        4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (nG : ℝ)⁻¹)) ≤
      Cmaj * (w : ℝ)⁻¹ := by
    calc
      _ = (Dmax : ℝ) *
            (((4 * W + 2 * Z : ℕ) : ℝ) *
              (c⁻¹ * (1 - c⁻¹)⁻¹ * (nval : ℝ)⁻¹)) +
          (Dmax : ℝ) * (2 * (H : ℝ) / (Bexc : ℝ)) +
          (Dmax : ℝ) *
            (4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (nG : ℝ)⁻¹)) := by ring
      _ ≤ (2 * CD * (12 + 2 * (scale : ℝ)) *
              (c⁻¹ * (1 - c⁻¹)⁻¹)) * (w : ℝ)⁻¹ +
          (2 * CD * AH) * (w : ℝ)⁻¹ +
          (8 * CD * (scale : ℝ) * (1 - c⁻¹)⁻¹) *
            (w : ℝ)⁻¹ := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = Cmaj * (w : ℝ)⁻¹ := by
        dsimp [Cmaj, reverseWindowDensityMajorantConstant, CD, AH]
        rw [hscaleR]
        ring
  simpa [W, p, Z, Dmax, Bexc, scale] using hsum.trans_lt hmajor

end Research

/-!
# Quarter-eighth-root radii for reverse windows
-/

namespace Research

open Filter Topology

/-- A quarter of the canonical eighth-root target scale. -/
def reverseTargetRadius (n : ℕ → ℕ) (K : ℕ) : ℕ :=
  targetEighthRoot n K / 4

/-- The quarter-eighth-root radius still tends to infinity. -/
theorem tendsto_reverseTargetRadius_atTop
    (n : ℕ → ℕ) (hmono : StrictMono n) :
    Tendsto (reverseTargetRadius n) atTop atTop := by
  rw [tendsto_atTop]
  intro w
  have hroot := tendsto_targetEighthRoot_atTop n hmono
  filter_upwards [hroot.eventually_ge_atTop (w * 4)] with K hK
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).2
  simpa [mul_comm] using hK

/-- The reverse radius is below the canonical root, while four times the
corresponding two-sided width controls the target from above. -/
theorem reverseTargetRadius_eighthPower_package
    (n : ℕ → ℕ) (K : ℕ) :
    let w := reverseTargetRadius n K
    w ^ 8 ≤ n K ∧ n K ≤ (4 * (2 * w + 1)) ^ 8 := by
  let e := targetEighthRoot n K
  let w := reverseTargetRadius n K
  have hwle : w ≤ e := by
    dsimp [w, reverseTargetRadius, e]
    exact Nat.div_le_self _ _
  have hrootUpper : n K ≤ (e + 1) ^ 8 :=
    (target_lt_eighthRoot_add_one_pow n K).le
  have heLt : e < 4 * (w + 1) := by
    dsimp [w, reverseTargetRadius, e]
    simpa using Nat.lt_mul_div_succ e (by norm_num : 0 < 4)
  have heOne : e + 1 ≤ 4 * (2 * w + 1) := by omega
  refine ⟨?_, hrootUpper.trans (Nat.pow_le_pow_left heOne 8)⟩
  exact (Nat.pow_le_pow_left hwle 8).trans
    (targetEighthRoot_pow_le n K)

/-- Eventual prefix-gcd growth at the canonical root gives the strict
quarter-gcd window needed by reverse isolation. -/
theorem four_reverseTargetRadius_lt_prefixGcd
    (n : ℕ → ℕ) (K : ℕ)
    (hroot : 0 < targetEighthRoot n K)
    (hgcd : 2 * targetEighthRoot n K ≤
      (4 * n K).gcd (sharpPrefixPeriod n K)) :
    4 * reverseTargetRadius n K <
      (4 * n K).gcd (sharpPrefixPeriod n K) := by
  have hfour : 4 * reverseTargetRadius n K ≤ targetEighthRoot n K := by
    dsimp [reverseTargetRadius]
    simpa [mul_comm] using Nat.mul_div_le (targetEighthRoot n K) 4
  omega

/-- The exceptional-modulus size condition is automatic at the reverse radius
for every fixed two-adic ceiling. -/
theorem eventually_reverseTargetRadius_exceptional_size
    (n : ℕ → ℕ) (hmono : StrictMono n) (V : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      let w := reverseTargetRadius n K
      2 * (4 * 2 ^ V) * ((w + 1) ^ 3) ^ 2 * w ≤ n K := by
  have hradius := tendsto_reverseTargetRadius_atTop n hmono
  filter_upwards [hradius.eventually_ge_atTop (max 1 (2 ^ V))] with K hK
  let w := reverseTargetRadius n K
  have hw1 : 1 ≤ w := (le_max_left _ _).trans hK
  have hwV : 2 ^ V ≤ w := (le_max_right _ _).trans hK
  have hsucc : w + 1 ≤ 2 * w := by omega
  have hfour : 4 * w ≤ targetEighthRoot n K := by
    dsimp [w, reverseTargetRadius]
    simpa [mul_comm] using Nat.mul_div_le (targetEighthRoot n K) 4
  calc
    2 * (4 * 2 ^ V) * ((w + 1) ^ 3) ^ 2 * w
        ≤ 2 * (4 * w) * (((2 * w) ^ 3) ^ 2) * w := by
          gcongr
    _ = 512 * w ^ 8 := by ring
    _ ≤ 65536 * w ^ 8 :=
      Nat.mul_le_mul_right (w ^ 8) (by norm_num)
    _ = (4 * w) ^ 8 := by ring
    _ ≤ targetEighthRoot n K ^ 8 := Nat.pow_le_pow_left hfour 8
    _ ≤ n K := targetEighthRoot_pow_le n K

end Research

/-!
# Reverse-window contradiction in the bounded two-adic branch
-/

namespace Research

open Filter Topology Real goldenRatio


/-- No positive ratio-gap sequence of uniformly bounded selected two-adic
order can have a fixed scaled-golden Lambert total. -/
theorem boundedOrder_scaledGolden_contradiction
    (n : ℕ → ℕ) (hpos : ∀ k, 0 < n k) (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k, c * (n k : ℝ) ≤ n (k + 1))
    (qden : ℕ) (hqden : 0 < qden) (T Tconj : ℝ)
    (hsum : HasSum (fun m : ℕ =>
      (selectedFibLambertCoeff n m : ℝ) * (φ⁻¹) ^ m) T)
    (htotal : InScaledGoldenPair qden T Tconj)
    (V : ℕ) (hV : ∀ k, twoAdicOrder (n k) ≤ V)
    (q : ℕ) (hqpos : 0 < q) (hq : (2 : ℝ) ≤ c ^ q) :
    False := by
  classical
  let ε : ℝ := (((qden : ℕ) : ℝ)⁻¹) ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdensityW := eventually_reverseWindow_density c hc q V
  have htailW : ∀ᶠ w : ℕ in atTop,
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) < 1 :=
    (tendsto_reverseWindowLinearBound_tailCap q V).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hnormW : ∀ᶠ w : ℕ in atTop,
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
        (2 * cutoffConjugateCap Tconj
          (reverseWindowLinearBound q V w)) < ε :=
    (tendsto_reverseWindowLinearBound_normProduct q V Tconj).eventually
      (gt_mem_nhds hε)
  have hradius := tendsto_reverseTargetRadius_atTop n hmono
  have hnumerical : ∀ᶠ K : ℕ in atTop,
      let w := reverseTargetRadius n K
      (0 < w ∧
        ∀ nval nG d H : ℕ,
          w ^ 8 ≤ nval →
          nval * (2 * w + 1) ^ 8 < nG →
          d ≤ q * (8 * Nat.clog 2 (2 * w + 1) + 1) →
          H ≤ reverseWindowLinearBound q V w →
          let W : ℕ := 2 * w + 1
          let p : ℕ := (4 * nval) * 2 ^ V
          let Z : ℕ := (4 * 2 ^ V) * w
          let Dmax : ℕ := (2 * d + 1) * (2 * d + 2)
          let Bexc : ℕ := (w + 1) ^ 3
          (Dmax : ℝ) *
            (((4 * W + 2 * Z : ℕ) : ℝ) *
                (c⁻¹ * (1 - c⁻¹)⁻¹ * (nval : ℝ)⁻¹) +
              2 * (H : ℝ) / (Bexc : ℝ) +
              4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (nG : ℝ)⁻¹)) < 1) ∧
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) < 1 ∧
      (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
        (2 * cutoffConjugateCap Tconj
          (reverseWindowLinearBound q V w)) < ε := by
    exact hradius.eventually (hdensityW.and (htailW.and hnormW))
  have hgcd := eventually_two_eighthRoot_le_prefixGcd_of_pair
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal q hqpos hq
  have hsize := eventually_reverseTargetRadius_exceptional_size n hmono V
  obtain ⟨Kodd, hKodd⟩ :=
    exists_eventually_odd_reduced_sharpPeriod n hpos V hV
  have hodd : ∀ᶠ K : ℕ in atTop,
      Odd (fibLambertPeriod (n K) /
        (fibLambertPeriod (n K)).gcd (sharpPrefixPeriod n K)) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨Kodd + 1, ?_⟩
    intro K hK
    exact hKodd K (by omega)
  have hall := hgcd.and (hsize.and (hodd.and hnumerical))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  obtain ⟨K, hNK, hnew⟩ :=
    exists_new_sharpPeriod_after n hpos hmono N
  have hdata := hN K hNK.le
  rcases hdata with ⟨hgcdK, hsizeK, hoddK, hnumK⟩
  let w := reverseTargetRadius n K
  let P := sharpPrefixPeriod n K
  have hw : 0 < w := hnumK.1.1
  have hrootPos : 0 < targetEighthRoot n K := by
    dsimp [w, reverseTargetRadius] at hw
    omega
  have hwindow : 4 * w < (4 * n K).gcd P := by
    exact four_reverseTargetRadius_lt_prefixGcd n K hrootPos
      (by simpa [P] using hgcdK)
  have hP : 0 < P := sharpPrefixPeriod_pos n hpos K
  have htwoQuot :=
    odd_three_reduced_twoPeriod_of_new_odd_reduced_sharpPeriod
      P (n K) hP (hpos K) (by simpa [P] using hnew)
        (by simpa [P] using hoddK)
  obtain ⟨X, r, v, hPX, hXbound, hX, hrpos, hrn, hdist⟩ :=
    exists_exact_belowHalf_multiplier_of_odd_reduced_twoPeriod
      P (n K) (hpos K) htwoQuot.1 htwoQuot.2
  let Dtarget := n K - r
  have hDpos : 0 < Dtarget := by dsimp [Dtarget]; omega
  have hDlt : Dtarget < n K := by dsimp [Dtarget]; omega
  have hg4dvd : (4 * n K).gcd P ∣ 2 * (2 * n K).gcd P := by
    exact gcd_four_mul_dvd_two_mul_gcd_two_mul (n K) P
  have hg4le : (4 * n K).gcd P ≤ 2 * (2 * n K).gcd P :=
    Nat.le_of_dvd (by positivity) hg4dvd
  have hwD : w < Dtarget := by
    have : 4 * w < 4 * Dtarget := by
      calc
        4 * w < (4 * n K).gcd P := hwindow
        _ ≤ 2 * (2 * n K).gcd P := hg4le
        _ = 4 * Dtarget := by
          dsimp [Dtarget]
          rw [← hdist]
          ring
    omega
  have hwr : w < r := by
    let d := (2 * n K).gcd P
    have hdpos : 0 < d := by
      dsimp [d]
      exact Nat.gcd_pos_of_pos_left P (by omega)
    have hfac : d * ((2 * n K) / d) = 2 * n K :=
      Nat.mul_div_cancel' (by dsimp [d]; exact Nat.gcd_dvd_left _ _)
    have hmul := Nat.mul_le_mul_left d htwoQuot.2
    have hthreeD : 3 * Dtarget ≤ n K := by
      rw [hfac] at hmul
      have hdEq : d = 2 * Dtarget := by
        dsimp [d, Dtarget]
        omega
      rw [hdEq] at hmul
      nlinarith
    have hfourD : 4 * w < 4 * Dtarget := by
      exact (Nat.mul_lt_mul_left (by norm_num : 0 < 4)).2 hwD
    dsimp [Dtarget] at hthreeD ⊢
    omega
  obtain ⟨hA, hpre, hmid, hpost⟩ :=
    reverse_belowHalf_dyadicChain_sandwiched_pattern_anyParity
      (n K) 1 w X r v (hpos K) (by norm_num) hX hrpos hrn hwr hwD
  have hDdvd : Dtarget ∣ n K := by
    apply (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
    rw [show 2 * Dtarget = (2 * n K).gcd P by
      dsimp [Dtarget]
      omega]
    exact Nat.gcd_dvd_left _ _
  let Q := n K / Dtarget
  have hQ : n K = Q * Dtarget := by
    dsimp [Q]
    exact (Nat.div_mul_cancel hDdvd).symm
  have hXcenter : Dtarget + X = n K * (2 * v + 1) := by
    have hDr : Dtarget + r = n K := by
      dsimp [Dtarget]
      omega
    rw [hX, ← add_assoc, hDr]
    ring
  let W := 2 * w + 1
  let Bval := n K * W ^ 8
  obtain ⟨G, hKG, hBG, hvalues, hGbound, hdcard⟩ :=
    exists_logarithmic_polynomial_threshold_package
      n hpos hmono c hc hratio q hq K W (by dsimp [W]; omega)
  let H := reverseWindowLogCutoffPosition
    n K G Bval w Dtarget X V q
  have hrootBounds := reverseTargetRadius_eighthPower_package n K
  have hnlow : w ^ 8 ≤ n K := by simpa [w] using hrootBounds.1
  have hnupper : n K ≤ (4 * (2 * w + 1)) ^ 8 := by
    simpa [w] using hrootBounds.2
  have hHbound : H ≤ reverseWindowLinearBound q V w := by
    dsimp [H]
    apply reverseWindowLogCutoffPosition_le_linearWindowBound
      n hpos hmono c hc hratio q K G w Dtarget X V hq
    · exact hDlt
    · exact hnupper
    · simpa [W] using hGbound
    · simpa [W] using hdcard
    · simpa [P] using hXbound
  have hdensity :
      let p := (4 * n K) * 2 ^ V
      let Z := (4 * 2 ^ V) * w
      let d := (laterPositionRange K G).card
      let Dmax := (2 * d + 1) * (2 * d + 2)
      (Dmax : ℝ) *
        (((4 * W + 2 * Z : ℕ) : ℝ) *
            (c⁻¹ * (1 - c⁻¹)⁻¹ * (n K : ℝ)⁻¹) +
          2 * (H : ℝ) / (((w + 1) ^ 3 : ℕ) : ℝ) +
          4 * (p : ℝ) * ((1 - c⁻¹)⁻¹ * (n G : ℝ)⁻¹)) < 1 := by
    exact hnumK.1.2 (n K) (n G) (laterPositionRange K G).card H
      hnlow (by simpa [Bval, W] using hBG)
      (by simpa [W] using hdcard) hHbound
  have htailMono : cutoffTailCap H ≤
      cutoffTailCap (reverseWindowLinearBound q V w) :=
    cutoffTailCap_mono hHbound
  have hconjMono : cutoffConjugateCap Tconj H ≤
      cutoffConjugateCap Tconj (reverseWindowLinearBound q V w) :=
    cutoffConjugateCap_mono Tconj hHbound
  have hpostCap :
      (φ⁻¹) ^ (w + 1) * (2 * cutoffTailCap H) < 1 := by
    have hr : 0 ≤ (φ⁻¹ : ℝ) := by positivity
    have hrle : φ⁻¹ ≤ (1 : ℝ) :=
      (inv_le_one₀ Real.goldenRatio_pos).2 Real.one_lt_goldenRatio.le
    have hpow : (φ⁻¹) ^ (w + 1) ≤ (φ⁻¹) ^ w := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr w) hrle
    have ht0 : 0 ≤ 2 * cutoffTailCap H :=
      mul_nonneg (by norm_num) (cutoffTailCap_nonneg H)
    have htB0 : 0 ≤ 2 * cutoffTailCap
        (reverseWindowLinearBound q V w) :=
      mul_nonneg (by norm_num)
        (cutoffTailCap_nonneg (reverseWindowLinearBound q V w))
    have htmono : 2 * cutoffTailCap H ≤
        2 * cutoffTailCap (reverseWindowLinearBound q V w) :=
      mul_le_mul_of_nonneg_left htailMono (by norm_num)
    calc
      (φ⁻¹) ^ (w + 1) * (2 * cutoffTailCap H) ≤
          (φ⁻¹) ^ w *
            (2 * cutoffTailCap (reverseWindowLinearBound q V w)) :=
        mul_le_mul hpow htmono ht0 (pow_nonneg hr w)
      _ < 1 := hnumK.2.1
  have hpreCap :
      (φ⁻¹) ^ w * (2 * cutoffTailCap H) *
        (2 * cutoffConjugateCap Tconj H) < ε := by
    have hpow : 0 ≤ (φ⁻¹ : ℝ) ^ w := by positivity
    have htmono : 2 * cutoffTailCap H ≤
        2 * cutoffTailCap (reverseWindowLinearBound q V w) :=
      mul_le_mul_of_nonneg_left htailMono (by norm_num)
    have hcmono : 2 * cutoffConjugateCap Tconj H ≤
        2 * cutoffConjugateCap Tconj
          (reverseWindowLinearBound q V w) :=
      mul_le_mul_of_nonneg_left hconjMono (by norm_num)
    have hfirst : (φ⁻¹) ^ w * (2 * cutoffTailCap H) ≤
        (φ⁻¹) ^ w *
          (2 * cutoffTailCap (reverseWindowLinearBound q V w)) :=
      mul_le_mul_of_nonneg_left htmono hpow
    have hcH0 : 0 ≤ 2 * cutoffConjugateCap Tconj H :=
      mul_nonneg (by norm_num) (cutoffConjugateCap_nonneg Tconj H)
    have hbaseB0 : 0 ≤ (φ⁻¹) ^ w *
        (2 * cutoffTailCap (reverseWindowLinearBound q V w)) :=
      mul_nonneg hpow (mul_nonneg (by norm_num)
        (cutoffTailCap_nonneg (reverseWindowLinearBound q V w)))
    calc
      _ ≤ (φ⁻¹) ^ w *
          (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
          (2 * cutoffConjugateCap Tconj H) :=
        mul_le_mul_of_nonneg_right hfirst hcH0
      _ ≤ (φ⁻¹) ^ w *
          (2 * cutoffTailCap (reverseWindowLinearBound q V w)) *
          (2 * cutoffConjugateCap Tconj
            (reverseWindowLinearBound q V w)) :=
        mul_le_mul_of_nonneg_left hcmono hbaseB0
      _ < ε := hnumK.2.2
  apply logarithmic_reverseWindow_finsetBlock_pair_contradiction
    n hpos hmono c hc hratio qden hqden T Tconj hsum htotal
      q hq K G Bval w Dtarget Q X V v ((w + 1) ^ 3) {K}
  · exact hKG
  · dsimp [Bval]
    exact mul_pos (hpos K) (pow_pos (by dsimp [W]; omega) 8)
  · simpa [Bval, W] using hvalues
  · exact hw
  · exact hwD
  · exact hDlt
  · positivity
  · exact hQ
  · exact hXcenter
  · intro j _ _ _
    exact hV j
  · simpa [w] using hsizeK
  · simp
  · intro k hk
    have hkEq : k = K := Finset.mem_singleton.mp hk
    subst k
    exact hKG
  · exact hPX
  · intro k hk
    have hkEq : k = K := Finset.mem_singleton.mp hk
    subst k
    exact dvd_trans (fibLambertPeriod_dvd_four_mul (n K))
      ⟨2 ^ V, by ring⟩
  · intro s hs
    simpa [Dtarget, selectedPositionFinsetCoeff_singleton,
      dyadicChainCoeff] using hpre s hs
  · simpa [Dtarget, selectedPositionFinsetCoeff_singleton,
      dyadicChainCoeff] using hmid
  · intro s hs
    simpa [Dtarget, selectedPositionFinsetCoeff_singleton,
      dyadicChainCoeff] using hpost s hs
  · simpa [H, W] using hdensity
  · simpa [H] using hpostCap
  · simpa [H, ε] using hpreCap

end Research

/-!
# Erdős problem 267
-/

namespace Research

open Real goldenRatio

/-- Every positive strictly increasing Fibonacci reciprocal subseries with a
uniform multiplicative index gap greater than one is irrational. -/
theorem irrational_reciprocal_fib_of_ratio_gap
    (n : ℕ → ℕ) (hpos : ∀ k : ℕ, 0 < n k)
    (hmono : StrictMono n)
    (c : ℝ) (hc : 1 < c)
    (hratio : ∀ k : ℕ, c * (n k : ℝ) ≤ n (k + 1)) :
    Irrational (∑' k : ℕ, (Nat.fib (n k) : ℝ)⁻¹) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  let r : ℚ := (a : ℚ) / (b : ℚ)
  have hcast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    simp [r]
  have hrat' : (∑' k : ℕ, (Nat.fib (n k) : ℝ)⁻¹) = (r : ℝ) :=
    hrat.trans hcast.symm
  obtain ⟨q, hqpos, hq⟩ := exists_ratio_doubling_block c hc
  obtain ⟨cfg, _hcover, hbounded, _htails⟩ :=
    exists_covered_boundedOrder_remainder_of_rational
      n hpos hmono c hc hratio q hqpos hq r hrat'
  obtain ⟨V, hV⟩ := hbounded
  have hposCfg := cfg.sequence_pos hpos
  have hmonoCfg := cfg.sequence_strictMono hmono
  have hratioCfg := cfg.sequence_ratioGap hmono c hratio
  obtain ⟨qden, hqden, hpair⟩ := cfg.total_pair
  have hsumCfg :=
    hasSum_selectedFibLambertCoeff cfg.sequence hposCfg hmonoCfg
  exact boundedOrder_scaledGolden_contradiction
    cfg.sequence hposCfg hmonoCfg c hc hratioCfg
      qden hqden
      ((√5)⁻¹ * (∑' t : ℕ,
        (Nat.fib (cfg.sequence t) : ℝ)⁻¹))
      cfg.conjugate hsumCfg
      (by simpa [DyadicDeletionConfig.sequence] using hpair)
      V hV q hqpos hq

end Research
