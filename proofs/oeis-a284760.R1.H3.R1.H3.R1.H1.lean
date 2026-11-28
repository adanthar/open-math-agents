import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.A284760H331

open Finset

/-- `p ∣ ∑_{i<p} i^m` when `p - 1 ∤ m` (`p` prime). -/
lemma sum_range_prime_pow_dvd (p m : ℕ) (hp : p.Prime) (hm : ¬ (p - 1) ∣ m) :
    (p : ℤ) ∣ ∑ i ∈ range p, ((i : ℕ) : ℤ) ^ m := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  set m' := m % (p - 1) with hm'
  have hm'0 : m' ≠ 0 := by
    intro h
    exact hm (Nat.dvd_of_mod_eq_zero h)
  have hm'lt : m' < p - 1 := Nat.mod_lt _ (by have := hp.two_le; omega)
  have hterm : ∀ x : ZMod p, x ^ m = x ^ m' := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow hm0, zero_pow hm'0]
    · conv_lhs => rw [← Nat.div_add_mod m (p - 1), pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hbij : ∑ i ∈ range p, ((i : ZMod p)) ^ m = ∑ x : ZMod p, x ^ m := by
    refine Finset.sum_nbij' (fun i => (i : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro i _
      exact mem_univ _
    · intro x _
      exact mem_range.2 (ZMod.val_lt x)
    · intro i hi
      exact ZMod.val_cast_of_lt (mem_range.1 hi)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro i _
      rfl
  rw [hbij]
  simp_rw [hterm]
  have := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) m' (by rw [ZMod.card]; exact hm'lt)
  exact this

/-- Three-term binomial expansion: `y³ ∣ (x+y)^(m+2) - x^(m+2) - (m+2) x^(m+1) y - C(m+2,2) x^m y²`. -/
lemma three_term (x y : ℤ) (m : ℕ) :
    y ^ 3 ∣ (x + y) ^ (m + 2) - x ^ (m + 2) - ((m + 2 : ℕ) : ℤ) * x ^ (m + 1) * y -
      (((m + 2).choose 2 : ℕ) : ℤ) * x ^ m * y ^ 2 := by
  rw [add_comm x y, add_pow, sum_range_succ', sum_range_succ', sum_range_succ']
  have key : ∀ i ∈ range m, y ^ 3 ∣ y ^ (i + 1 + 1 + 1) * x ^ (m + 2 - (i + 1 + 1 + 1)) *
      (((m + 2).choose (i + 1 + 1 + 1) : ℕ) : ℤ) := by
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow y (by omega)) _) _
  have h := dvd_sum key
  have e1 : m + 2 - (0 + 1 + 1) = m := by omega
  have e2 : m + 2 - (0 + 1) = m + 1 := by omega
  rw [e1, e2, Nat.sub_zero, show (0 + 1 + 1 : ℕ) = 2 from rfl, show (0 + 1 : ℕ) = 1 from rfl,
    Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one]
  have e3 : ∀ S : ℤ, S + y ^ 2 * x ^ m * (((m + 2).choose 2 : ℕ) : ℤ) +
      y * x ^ (m + 1) * ((m + 2 : ℕ) : ℤ) + 1 * x ^ (m + 2) * ((1 : ℕ) : ℤ) - x ^ (m + 2) -
      ((m + 2 : ℕ) : ℤ) * x ^ (m + 1) * y - (((m + 2).choose 2 : ℕ) : ℤ) * x ^ m * y ^ 2 = S :=
    fun S => by push_cast; ring
  rw [e3]
  exact h

/-- Odd pairing: for odd `N` and odd `r`, `N ∣ ∑_{1 ≤ i < N} i^r`. -/
lemma odd_pairing (N r : ℕ) (hN : Odd N) (hr : Odd r) :
    (N : ℤ) ∣ ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r := by
  have hrefl : ∑ i ∈ Ico 1 N, ((N : ℤ) - i) ^ r = ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r := by
    have h := Finset.sum_Ico_reflect (fun i => ((i : ℕ) : ℤ) ^ r) 1 (m := N) (n := N) (by omega)
    rw [show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega] at h
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [Nat.cast_sub (show i ≤ N by omega)]
  have h2 : (N : ℤ) ∣ 2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r := by
    have : 2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r =
        ∑ i ∈ Ico 1 N, (((i : ℕ) : ℤ) ^ r + ((N : ℤ) - i) ^ r) := by
      rw [sum_add_distrib, hrefl]
      ring
    rw [this]
    refine dvd_sum fun i _ => ?_
    have := Odd.add_dvd_pow_add_pow ((i : ℕ) : ℤ) ((N : ℤ) - i) hr
    rwa [add_sub_cancel] at this
  obtain ⟨s, hs⟩ := hN
  obtain ⟨c, hc⟩ := h2
  refine ⟨c * (s + 1) - ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r, ?_⟩
  have hN' : (N : ℤ) = 2 * s + 1 := by exact_mod_cast hs
  have : (∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r) * (2 * s + 2) = (N : ℤ) * c * (s + 1) := by
    rw [show (∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r) * (2 * s + 2) =
      (2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r) * (s + 1) by ring, hc]
  rw [hN'] at this ⊢
  nlinarith [this]

/-- `range`-version of the odd pairing. -/
lemma odd_pairing_range (N r : ℕ) (hN : Odd N) (hr : Odd r) :
    (N : ℤ) ∣ ∑ i ∈ range N, ((i : ℕ) : ℤ) ^ r := by
  have hpos : 0 < N := hN.pos
  have h : ∑ i ∈ range N, ((i : ℕ) : ℤ) ^ r = ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ r := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos]
    simp [zero_pow hr.pos.ne']
  rw [h]
  exact odd_pairing N r hN hr

/-- Block decomposition of a sum over `range (P q)`. -/
lemma sum_range_mul_blocks (f : ℕ → ℤ) (P q : ℕ) :
    ∑ i ∈ range (P * q), f i = ∑ b ∈ range q, ∑ a ∈ range P, f (P * b + a) := by
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- One lifting step: `p^(j+2) ∣ ∑_{i < p^j p} i^m - p ∑_{i < p^j} i^m` (`m = m'+2` even). -/
lemma lift_step (p m' j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hev : Even m') (hj : 1 ≤ j) :
    (p : ℤ) ^ (j + 2) ∣ ∑ i ∈ range (p ^ j * p), ((i : ℕ) : ℤ) ^ (m' + 2) -
      (p : ℤ) * ∑ i ∈ range (p ^ j), ((i : ℕ) : ℤ) ^ (m' + 2) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [sum_range_mul_blocks]
  set P : ℤ := (p : ℤ) ^ j with hP
  set A := ∑ a ∈ range (p ^ j), ((a : ℕ) : ℤ) ^ (m' + 2) with hA
  set B1 := ∑ a ∈ range (p ^ j), ((a : ℕ) : ℤ) ^ (m' + 1) with hB1
  set B0 := ∑ a ∈ range (p ^ j), ((a : ℕ) : ℤ) ^ m' with hB0
  set C : ℤ := (((m' + 2).choose 2 : ℕ) : ℤ) with hC
  set K : ℤ := ((m' + 2 : ℕ) : ℤ) with hK
  have e1 : ∀ b : ℕ, ∑ a ∈ range (p ^ j), (((a : ℕ) : ℤ) ^ (m' + 2) +
      K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
      C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2) =
      A + K * P * B1 * ((b : ℕ) : ℤ) + C * P ^ 2 * B0 * ((b : ℕ) : ℤ) ^ 2 := by
    intro b
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
    ring
  have hX : ∑ b ∈ range p, ∑ a ∈ range (p ^ j), ((p ^ j * b + a : ℕ) : ℤ) ^ (m' + 2) =
      ∑ b ∈ range p, ∑ a ∈ range (p ^ j), (((p ^ j * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
          C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2)) +
      ∑ b ∈ range p, ∑ a ∈ range (p ^ j), (((a : ℕ) : ℤ) ^ (m' + 2) +
        K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
        C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  have hT : ∑ b ∈ range p, ∑ a ∈ range (p ^ j), (((a : ℕ) : ℤ) ^ (m' + 2) +
        K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
        C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2) =
      (p : ℤ) * A + K * P * B1 * ∑ b ∈ range p, ((b : ℕ) : ℤ) +
        C * P ^ 2 * B0 * ∑ b ∈ range p, ((b : ℕ) : ℤ) ^ 2 := by
    rw [sum_congr rfl fun b _ => e1 b, sum_add_distrib, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, ← mul_sum, ← mul_sum]
  rw [hX, hT]
  -- the three pieces
  have hD : (p : ℤ) ^ (j + 2) ∣ ∑ b ∈ range p, ∑ a ∈ range (p ^ j),
      (((p ^ j * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
          C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2)) := by
    refine dvd_sum fun b _ => dvd_sum fun a _ => ?_
    have h := three_term ((a : ℕ) : ℤ) (P * ((b : ℕ) : ℤ)) m'
    have hP3 : (p : ℤ) ^ (j + 2) ∣ (P * ((b : ℕ) : ℤ)) ^ 3 := by
      rw [mul_pow, hP, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have key : ((p ^ j * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) +
          C * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2) =
        (((a : ℕ) : ℤ) + P * ((b : ℕ) : ℤ)) ^ (m' + 2) - ((a : ℕ) : ℤ) ^ (m' + 2) -
          ((m' + 2 : ℕ) : ℤ) * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)) -
          (((m' + 2).choose 2 : ℕ) : ℤ) * ((a : ℕ) : ℤ) ^ m' * (P * ((b : ℕ) : ℤ)) ^ 2 := by
      rw [hK, hC, hP]
      push_cast
      ring
    rw [key]
    exact dvd_trans hP3 h
  have hS1 : (p : ℤ) ∣ ∑ b ∈ range p, ((b : ℕ) : ℤ) := by
    have := sum_range_prime_pow_dvd p 1 hp (by
      intro h
      have := Nat.le_of_dvd one_pos h
      omega)
    simpa using this
  have hS2 : (p : ℤ) ∣ ∑ b ∈ range p, ((b : ℕ) : ℤ) ^ 2 :=
    sum_range_prime_pow_dvd p 2 hp (by
      intro h
      have := Nat.le_of_dvd two_pos h
      omega)
  have hB1d : (p : ℤ) ^ j ∣ B1 := by
    have := odd_pairing_range (p ^ j) (m' + 1) (hpodd.pow) (hev.add_one)
    push_cast at this
    exact this
  have h2 : (p : ℤ) ^ (j + 2) ∣ K * P * B1 * ∑ b ∈ range p, ((b : ℕ) : ℤ) := by
    obtain ⟨u, hu⟩ := hB1d
    obtain ⟨v, hv⟩ := hS1
    rw [hu, hv, hP]
    have : K * (p : ℤ) ^ j * ((p : ℤ) ^ j * u) * ((p : ℤ) * v) =
        (p : ℤ) ^ (2 * j + 1) * (K * u * v) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h3 : (p : ℤ) ^ (j + 2) ∣ C * P ^ 2 * B0 * ∑ b ∈ range p, ((b : ℕ) : ℤ) ^ 2 := by
    obtain ⟨w, hw⟩ := hS2
    rw [hw, hP]
    have : C * ((p : ℤ) ^ j) ^ 2 * B0 * ((p : ℤ) * w) = (p : ℤ) ^ (2 * j + 1) * (C * B0 * w) := by
      ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have key : ∀ D T1 T2 : ℤ, D + ((p : ℤ) * A + T1 + T2) - (p : ℤ) * A = D + (T1 + T2) :=
    fun D T1 T2 => by ring
  rw [key]
  exact dvd_add hD (dvd_add h2 h3)

/-- Lifting: `p^(j+1) ∣ ∑_{i < p^j} i^m - p^(j-1) ∑_{i < p} i^m` for `j ≥ 1` (`m = m'+2` even). -/
lemma lift (p m' : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hev : Even m') (j : ℕ) (hj : 1 ≤ j) :
    (p : ℤ) ^ (j + 1) ∣ ∑ i ∈ range (p ^ j), ((i : ℕ) : ℤ) ^ (m' + 2) -
      (p : ℤ) ^ (j - 1) * ∑ i ∈ range p, ((i : ℕ) : ℤ) ^ (m' + 2) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep := lift_step p m' j hp hp5 hev hj
    rw [show p ^ j * p = p ^ (j + 1) by ring] at hstep
    have key : ∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ (m' + 2) -
        (p : ℤ) ^ (j + 1 - 1) * ∑ i ∈ range p, ((i : ℕ) : ℤ) ^ (m' + 2) =
        (∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ (m' + 2) -
          (p : ℤ) * ∑ i ∈ range (p ^ j), ((i : ℕ) : ℤ) ^ (m' + 2)) +
        (p : ℤ) * (∑ i ∈ range (p ^ j), ((i : ℕ) : ℤ) ^ (m' + 2) -
          (p : ℤ) ^ (j - 1) * ∑ i ∈ range p, ((i : ℕ) : ℤ) ^ (m' + 2)) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [key]
    refine dvd_add (by rw [show j + 1 + 1 = j + 2 by ring]; exact hstep) ?_
    rw [pow_succ, mul_comm ((p : ℤ) ^ (j + 1)) (p : ℤ)]
    exact mul_dvd_mul_left _ ih

/-- Periodicity: `p^(k+1) ∣ ∑_{i < p^k t} i^m - t ∑_{i < p^k} i^m` (`m = m'+2` even, `k ≥ 1`). -/
lemma periodic2 (p m' k t : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hev : Even m') (hk : 1 ≤ k) :
    (p : ℤ) ^ (k + 1) ∣ ∑ i ∈ range (p ^ k * t), ((i : ℕ) : ℤ) ^ (m' + 2) -
      (t : ℤ) * ∑ i ∈ range (p ^ k), ((i : ℕ) : ℤ) ^ (m' + 2) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  rw [sum_range_mul_blocks]
  set P : ℤ := (p : ℤ) ^ k with hP
  set A := ∑ a ∈ range (p ^ k), ((a : ℕ) : ℤ) ^ (m' + 2) with hA
  set B1 := ∑ a ∈ range (p ^ k), ((a : ℕ) : ℤ) ^ (m' + 1) with hB1
  set K : ℤ := ((m' + 2 : ℕ) : ℤ) with hK
  have e1 : ∀ b : ℕ, ∑ a ∈ range (p ^ k), (((a : ℕ) : ℤ) ^ (m' + 2) +
      K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ))) = A + K * P * B1 * ((b : ℕ) : ℤ) := by
    intro b
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  have hX : ∑ b ∈ range t, ∑ a ∈ range (p ^ k), ((p ^ k * b + a : ℕ) : ℤ) ^ (m' + 2) =
      ∑ b ∈ range t, ∑ a ∈ range (p ^ k), (((p ^ k * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)))) +
      ∑ b ∈ range t, ∑ a ∈ range (p ^ k), (((a : ℕ) : ℤ) ^ (m' + 2) +
        K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  have hT : ∑ b ∈ range t, ∑ a ∈ range (p ^ k), (((a : ℕ) : ℤ) ^ (m' + 2) +
        K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ))) =
      (t : ℤ) * A + K * P * B1 * ∑ b ∈ range t, ((b : ℕ) : ℤ) := by
    rw [sum_congr rfl fun b _ => e1 b, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum]
  rw [hX, hT]
  have hD : (p : ℤ) ^ (k + 1) ∣ ∑ b ∈ range t, ∑ a ∈ range (p ^ k),
      (((p ^ k * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ)))) := by
    refine dvd_sum fun b _ => dvd_sum fun a _ => ?_
    have h := sq_dvd_add_pow_sub_sub (P * ((b : ℕ) : ℤ)) ((a : ℕ) : ℤ) (m' + 2)
    have hP2 : (p : ℤ) ^ (k + 1) ∣ (P * ((b : ℕ) : ℤ)) ^ 2 := by
      rw [mul_pow, hP, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have key : ((p ^ k * b + a : ℕ) : ℤ) ^ (m' + 2) -
        (((a : ℕ) : ℤ) ^ (m' + 2) + K * ((a : ℕ) : ℤ) ^ (m' + 1) * (P * ((b : ℕ) : ℤ))) =
        (((a : ℕ) : ℤ) + P * ((b : ℕ) : ℤ)) ^ (m' + 2) -
          ((a : ℕ) : ℤ) ^ (m' + 2 - 1) * (P * ((b : ℕ) : ℤ)) * ((m' + 2 : ℕ) : ℤ) -
          ((a : ℕ) : ℤ) ^ (m' + 2) := by
      rw [hK, hP, show m' + 2 - 1 = m' + 1 by omega]
      push_cast
      ring
    rw [key]
    exact dvd_trans hP2 h
  have hB1d : (p : ℤ) ^ k ∣ B1 := by
    have := odd_pairing_range (p ^ k) (m' + 1) (hpodd.pow) (hev.add_one)
    push_cast at this
    exact this
  have h2 : (p : ℤ) ^ (k + 1) ∣ K * P * B1 * ∑ b ∈ range t, ((b : ℕ) : ℤ) := by
    obtain ⟨u, hu⟩ := hB1d
    rw [hu, hP]
    have : K * (p : ℤ) ^ k * ((p : ℤ) ^ k * u) * ∑ b ∈ range t, ((b : ℕ) : ℤ) =
        (p : ℤ) ^ (2 * k) * (K * u * ∑ b ∈ range t, ((b : ℕ) : ℤ)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have key : ∀ D T1 : ℤ, D + ((t : ℤ) * A + T1) - (t : ℤ) * A = D + T1 := fun D T1 => by ring
  rw [key]
  exact dvd_add hD h2

/-- Second-order pairing: for odd `N` and odd `e = e'+2`, `N³ ∣ 2S - e N V`. -/
lemma pair2 (N e' : ℕ) (hN : Odd N) (he' : Odd e') :
    (N : ℤ) ^ 3 ∣ 2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ (e' + 2) -
      ((e' + 2 : ℕ) : ℤ) * N * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ (e' + 1) := by
  have hrefl : ∑ i ∈ Ico 1 N, ((N : ℤ) - i) ^ (e' + 2) = ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ (e' + 2) := by
    have h := Finset.sum_Ico_reflect (fun i => ((i : ℕ) : ℤ) ^ (e' + 2)) 1 (m := N) (n := N)
      (by omega)
    rw [show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega] at h
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [Nat.cast_sub (show i ≤ N by omega)]
  have hterm : ∀ i ∈ Ico 1 N, (N : ℤ) ^ 3 ∣ ((N : ℤ) - i) ^ (e' + 2) + ((i : ℕ) : ℤ) ^ (e' + 2) -
      ((e' + 2 : ℕ) : ℤ) * N * ((i : ℕ) : ℤ) ^ (e' + 1) +
      (((e' + 2).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * ((i : ℕ) : ℤ) ^ e' := by
    intro i _
    have h := three_term (-((i : ℕ) : ℤ)) (N : ℤ) e'
    have h1 : (-((i : ℕ) : ℤ)) ^ (e' + 2) = -((i : ℕ) : ℤ) ^ (e' + 2) :=
      (he'.add_even even_two).neg_pow _
    have h2 : (-((i : ℕ) : ℤ)) ^ (e' + 1) = ((i : ℕ) : ℤ) ^ (e' + 1) := he'.add_one.neg_pow _
    have h3 : (-((i : ℕ) : ℤ)) ^ e' = -((i : ℕ) : ℤ) ^ e' := he'.neg_pow _
    rw [h1, h2, h3] at h
    have key : ((N : ℤ) - i) ^ (e' + 2) + ((i : ℕ) : ℤ) ^ (e' + 2) -
        ((e' + 2 : ℕ) : ℤ) * N * ((i : ℕ) : ℤ) ^ (e' + 1) +
        (((e' + 2).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * ((i : ℕ) : ℤ) ^ e' =
        (-((i : ℕ) : ℤ) + N) ^ (e' + 2) - -((i : ℕ) : ℤ) ^ (e' + 2) -
          ((e' + 2 : ℕ) : ℤ) * ((i : ℕ) : ℤ) ^ (e' + 1) * N -
          (((e' + 2).choose 2 : ℕ) : ℤ) * -((i : ℕ) : ℤ) ^ e' * (N : ℤ) ^ 2 := by ring
    rw [key]
    exact h
  have hsum : 2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ (e' + 2) -
      ((e' + 2 : ℕ) : ℤ) * N * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ (e' + 1) =
      ∑ i ∈ Ico 1 N, (((N : ℤ) - i) ^ (e' + 2) + ((i : ℕ) : ℤ) ^ (e' + 2) -
        ((e' + 2 : ℕ) : ℤ) * N * ((i : ℕ) : ℤ) ^ (e' + 1) +
        (((e' + 2).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * ((i : ℕ) : ℤ) ^ e') -
      (((e' + 2).choose 2 : ℕ) : ℤ) * (N : ℤ) ^ 2 * ∑ i ∈ Ico 1 N, ((i : ℕ) : ℤ) ^ e' := by
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, hrefl, ← mul_sum, ← mul_sum]
    ring
  rw [hsum]
  refine dvd_sub (dvd_sum hterm) ?_
  obtain ⟨c, hc⟩ := odd_pairing N e' hN he'
  rw [hc]
  exact ⟨(((e' + 2).choose 2 : ℕ) : ℤ) * c, by ring⟩

end OMA.A284760H331
