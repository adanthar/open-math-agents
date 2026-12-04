import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

-- Step Erdos50.erdos_50.R2.H2.R2.H1: hypothesis H1 of reduction Erdos50.erdos_50.R2.H2.R2
-- Credit: @adanthar
-- H1 := ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → q.den ≤ 3 →   ∃ d : ℕ, 0 < d ∧ (q : ℝ) = (d.totient : ℝ) / d
-- Proof: q ∈ {1/2, 1/3, 2/3} = {φ(2)/2, φ(6)/6, φ(3)/3}.

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q hq0 hq1 hden
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq1' : q < 1 := by exact_mod_cast hq1
  have hnum0 : 0 < q.num := Rat.num_pos.mpr hq0'
  have hnumlt : q.num < q.den := by
    exact Rat.num_lt_denom_iff.mpr hq1'
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hden0 : 0 < q.den := q.den_pos
  interval_cases hd : q.den
  · omega
  · have hn : q.num = 1 := by omega
    refine ⟨2, by norm_num, ?_⟩
    rw [hq, hn, Nat.totient_prime Nat.prime_two]
    norm_num
  · have hn : q.num = 1 ∨ q.num = 2 := by omega
    rcases hn with hn | hn
    · refine ⟨6, by norm_num, ?_⟩
      rw [hq, hn, show Nat.totient 6 = 2 by decide]
      norm_num
    · refine ⟨3, by norm_num, ?_⟩
      rw [hq, hn, Nat.totient_prime Nat.prime_three]
      norm_num
