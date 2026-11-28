import Mathlib

/-!
# Signed sums modulo powers of two (A300307, A300190)

Key lemma: if `a 0, …, a (m-1)` are integers with `v₂(a s) = s`, then the `2^m` subset sums
`∑_{s ∈ A} a s` are pairwise incongruent modulo `2^m`, so they hit every residue exactly once.
-/

namespace SignedSums

open Finset

/-- Existence half of the key lemma, by induction on `m` (read off the binary digits). -/
theorem exists_subset_sum (m : ℕ) : ∀ (a : ℕ → ℤ), (∀ s < m, ∃ u, Odd u ∧ a s = 2 ^ s * u) →
    ∀ c : ℤ, ∃ A ∈ (range m).powerset, (2 ^ m : ℤ) ∣ (∑ i ∈ A, a i) - c := by
  induction m with
  | zero => intro a _ c; exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    intro a ha c
    obtain ⟨u0, hu0, ha0⟩ := ha 0 (Nat.succ_pos m)
    simp only [pow_zero, one_mul] at ha0
    set b : ℕ → ℤ := fun i => a (i + 1) / 2 with hb_def
    have hab : ∀ i < m, a (i + 1) = 2 * b i := by
      intro i hi
      obtain ⟨u, -, hu⟩ := ha (i + 1) (by omega)
      simp only [hb_def, hu, pow_succ]
      rw [show (2:ℤ) ^ i * 2 * u = 2 * (2 ^ i * u) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    have hb : ∀ s < m, ∃ u, Odd u ∧ b s = 2 ^ s * u := by
      intro s hs
      obtain ⟨u, hu, hu'⟩ := ha (s + 1) (by omega)
      refine ⟨u, hu, ?_⟩
      have := hab s hs
      rw [hu', pow_succ] at this
      linarith
    let f : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
    have hsum : ∀ A' ∈ (range m).powerset, ∑ i ∈ A'.map f, a i = 2 * ∑ i ∈ A', b i := by
      intro A' hA'
      rw [sum_map, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      exact hab i (mem_range.1 (mem_powerset.1 hA' hi))
    have hsub : ∀ A' ∈ (range m).powerset, A'.map f ⊆ range (m + 1) := by
      intro A' hA' x hx
      simp only [mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := mem_range.1 (mem_powerset.1 hA' hy)
      simp [f]; omega
    have h0 : ∀ A' : Finset ℕ, 0 ∉ A'.map f := by
      intro A' h; simp [f] at h
    rcases Int.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨A', hA', hd⟩ := ih b hb k
      refine ⟨A'.map f, mem_powerset.2 (hsub A' hA'), ?_⟩
      rw [hsum A' hA', hk, pow_succ]
      have : 2 * ∑ i ∈ A', b i - (k + k) = (∑ i ∈ A', b i - k) * 2 := by ring
      rw [this]; exact mul_dvd_mul_right hd 2
    · obtain ⟨j, hj⟩ := hu0
      obtain ⟨A', hA', hd⟩ := ih b hb (k - j)
      refine ⟨insert 0 (A'.map f), mem_powerset.2 ?_, ?_⟩
      · exact insert_subset (mem_range.2 (Nat.succ_pos m)) (hsub A' hA')
      · rw [sum_insert (h0 A'), hsum A' hA', ha0, hk, hj, pow_succ]
        have : 2 * j + 1 + 2 * ∑ i ∈ A', b i - (2 * k + 1) = (∑ i ∈ A', b i - (k - j)) * 2 := by
          ring
        rw [this]; exact mul_dvd_mul_right hd 2

/-- Exactly one subset of `range m` has its sum in a given class mod `2^m`. -/
theorem card_subset_sum_eq_one (m : ℕ) (a : ℕ → ℤ) (ha : ∀ s < m, ∃ u, Odd u ∧ a s = 2 ^ s * u)
    (c : ℤ) : ((range m).powerset.filter fun A => (2 ^ m : ℤ) ∣ (∑ i ∈ A, a i) - c).card = 1 := by
  rw [card_eq_one]
  obtain ⟨A, hA, hd⟩ := exists_subset_sum m a ha c
  refine ⟨A, ?_⟩
  ext B
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hB, hdB⟩
    -- injectivity from surjectivity and equal cardinalities
    have hinj := Finset.inj_on_of_surj_on_of_card_le
      (s := (range m).powerset) (t := (univ : Finset (ZMod (2 ^ m))))
      (fun A _ => ((∑ i ∈ A, a i : ℤ) : ZMod (2 ^ m))) (fun _ _ => mem_univ _)
      (by
        intro z _
        obtain ⟨A, hA, hd⟩ := exists_subset_sum m a ha (z.val : ℤ)
        refine ⟨A, hA, ?_⟩
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val : ℤ) (∑ i ∈ A, a i) (2 ^ m)).2
          (by exact_mod_cast hd)
        rw [← this]; simp)
      (by simp [card_powerset, ZMod.card])
    apply hinj hB hA
    have e1 := (ZMod.intCast_eq_intCast_iff_dvd_sub c (∑ i ∈ B, a i) (2 ^ m)).2
      (by exact_mod_cast hdB)
    have e2 := (ZMod.intCast_eq_intCast_iff_dvd_sub c (∑ i ∈ A, a i) (2 ^ m)).2
      (by exact_mod_cast hd)
    rw [← e1, ← e2]
  · rintro rfl; exact ⟨hA, hd⟩

/-- Counting: if `J ⊆ U` carries a "binary basis" (`J = e '' range m` with `v₂(t (e s)) = s`),
then every residue class mod `2^m` contains exactly `2^(|U| - m)` subset sums of `U`. -/
theorem card_filter_dvd (m : ℕ) (t : ℕ → ℤ) (e : ℕ ↪ ℕ)
    (hval : ∀ s < m, ∃ u, Odd u ∧ t (e s) = 2 ^ s * u) :
    ∀ (K : Finset ℕ), Disjoint K ((range m).map e) → ∀ c : ℤ,
      (((range m).map e ∪ K).powerset.filter fun S =>
        (2 ^ m : ℤ) ∣ (∑ k ∈ S, t k) - c).card = 2 ^ K.card := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _ c
    simp only [union_empty, card_empty, pow_zero]
    rw [← card_subset_sum_eq_one m (fun s => t (e s)) hval c]
    symm
    refine card_bij (fun A _ => A.map e) ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_powerset] at hA ⊢
      refine ⟨map_subset_map.2 hA.1, ?_⟩
      rw [sum_map]; exact hA.2
    · intro A _ B _ h; exact map_injective e h
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      refine ⟨(range m).filter (fun i => e i ∈ B), ?_, ?_⟩
      · simp only [mem_filter, mem_powerset]
        refine ⟨filter_subset _ _, ?_⟩
        have : ((range m).filter (fun i => e i ∈ B)).map e = B := by
          ext y; simp only [mem_map, mem_filter, mem_range]
          constructor
          · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi
          · intro hy
            obtain ⟨i, hi, rfl⟩ := mem_map.1 (hB.1 hy)
            exact ⟨i, ⟨mem_range.1 hi, hy⟩, rfl⟩
        have h2 := hB.2
        rw [← this, sum_map] at h2; exact h2
      · ext y; simp only [mem_map, mem_filter, mem_range]
        constructor
        · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi
        · intro hy
          obtain ⟨i, hi, rfl⟩ := mem_map.1 (hB.1 hy)
          exact ⟨i, ⟨mem_range.1 hi, hy⟩, rfl⟩
  | @insert x K hx ih =>
    intro hdis c
    have hxJ : x ∉ (range m).map e := disjoint_left.1 hdis (mem_insert_self x K)
    have hdis' : Disjoint K ((range m).map e) := disjoint_of_subset_left (subset_insert x K) hdis
    have hxU : x ∉ (range m).map e ∪ K := by simp only [mem_union, not_or]; exact ⟨hxJ, hx⟩
    rw [show (range m).map e ∪ insert x K = insert x ((range m).map e ∪ K) by
      ext; simp only [mem_union, mem_insert]; tauto]
    rw [powerset_insert, filter_union, card_union_of_disjoint]
    · rw [filter_image, card_image_of_injOn]
      · have h2 : ((((range m).map e ∪ K).powerset.filter fun S =>
            (2 ^ m : ℤ) ∣ (∑ k ∈ insert x S, t k) - c)) =
            (((range m).map e ∪ K).powerset.filter fun S =>
            (2 ^ m : ℤ) ∣ (∑ k ∈ S, t k) - (c - t x)) := by
          apply filter_congr
          intro S hS
          have : x ∉ S := fun h => hxU (mem_powerset.1 hS h)
          rw [sum_insert this]
          constructor <;> intro h <;> convert h using 1 <;> ring
        rw [h2, ih hdis' c, ih hdis' (c - t x), card_insert_of_notMem hx]
        ring
      · intro S hS T hT hST
        have hS' : x ∉ S := fun h => hxU (mem_powerset.1 (mem_filter.1 hS).1 h)
        have hT' : x ∉ T := fun h => hxU (mem_powerset.1 (mem_filter.1 hT).1 h)
        have := congrArg (fun U => U.erase x) hST
        simpa [erase_insert hS', erase_insert hT'] using this
    · rw [disjoint_left]
      intro S hS hS2
      have hS' : x ∉ S := fun h => hxU (mem_powerset.1 (mem_filter.1 hS).1 h)
      obtain ⟨T, -, rfl⟩ := mem_image.1 (mem_filter.1 hS2).1
      exact hS' (mem_insert_self x T)

/-- **Signed sums mod `2^(m+1)`.** Let `U` be a finite index set containing a binary basis
`e 0, …, e (m-1)` (`v₂(t (e s)) = s`), and suppose `t₀ + ∑_{k∈U} t k` is even. Then exactly
`2^(|U| - m)` of the `2^|U|` sign patterns make `t₀ ± t k ± ⋯` divisible by `2^(m+1)`. -/
theorem card_signed (m : ℕ) (t : ℕ → ℤ) (e : ℕ ↪ ℕ)
    (hval : ∀ s < m, ∃ u, Odd u ∧ t (e s) = 2 ^ s * u)
    (U : Finset ℕ) (hJU : (range m).map e ⊆ U) (t₀ : ℤ) (hev : 2 ∣ t₀ + ∑ k ∈ U, t k) :
    (U.powerset.filter fun S =>
      (2 ^ (m + 1) : ℤ) ∣ t₀ + ∑ k ∈ U, (if k ∈ S then -t k else t k)).card
      = 2 ^ (U.card - m) := by
  obtain ⟨c, hc⟩ := hev
  have hU : U = (range m).map e ∪ (U \ (range m).map e) := by
    rw [union_sdiff_of_subset hJU]
  have hK : (U \ (range m).map e).card = U.card - m := by
    rw [card_sdiff_of_subset hJU, card_map, card_range]
  rw [← hK, ← card_filter_dvd m t e hval (U \ (range m).map e) sdiff_disjoint c, ← hU]
  congr 1
  apply filter_congr
  intro S hS
  have hS' := mem_powerset.1 hS
  have key : ∑ k ∈ U, (if k ∈ S then -t k else t k) = ∑ k ∈ U, t k - 2 * ∑ k ∈ S, t k := by
    have : ∀ k, (if k ∈ S then -t k else t k) = t k - 2 * (if k ∈ S then t k else 0) := by
      intro k; split_ifs <;> ring
    simp only [this, sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.2 hS']
  rw [key, show t₀ + (∑ k ∈ U, t k - 2 * ∑ k ∈ S, t k) = 2 * (c - ∑ k ∈ S, t k) by
    linarith, pow_succ', mul_dvd_mul_iff_left two_ne_zero, dvd_sub_comm]

/-! ## A300307: `1 ± 3 ± 6 ± ⋯ ± T(n) ≡ 0 (mod n)` -/

/-- Triangular numbers. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

lemma two_mul_T (k : ℕ) : 2 * T k = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- A300307(n): sign patterns `S` (the set of terms taken with a minus sign, among `2..n`)
with `n ∣ T 1 ± T 2 ± ⋯ ± T n`. -/
def a (n : ℕ) : ℕ :=
  ((Icc 2 n).powerset.filter fun S =>
    (n : ℤ) ∣ (T 1 : ℤ) + ∑ k ∈ Icc 2 n, (if k ∈ S then -(T k : ℤ) else T k)).card

lemma sum_T (N : ℕ) (hN : 1 ≤ N) : (T 1 + ∑ k ∈ Icc 2 N, T k) * 6 = N * (N + 1) * (N + 2) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, add_mul, ih]
    have := two_mul_T (N + 1)
    nlinarith

/-- The binary basis for triangular numbers: `T 2 = 3` and `T (2^(s+1) - 1) = 2^s (2^(s+1) - 1)`. -/
def eT (s : ℕ) : ℕ := if s = 0 then 2 else 2 ^ (s + 1) - 1

lemma eT_injective : Function.Injective eT := by
  intro s r h
  have hs := Nat.one_le_two_pow (n := s); have hr := Nat.one_le_two_pow (n := r)
  unfold eT at h
  rcases Nat.eq_zero_or_pos s with rfl | hs0 <;> rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rfl
  · simp only [↓reduceIte, if_neg (Nat.pos_iff_ne_zero.1 hr0)] at h
    rw [pow_succ] at h; omega
  · simp only [↓reduceIte, if_neg (Nat.pos_iff_ne_zero.1 hs0)] at h
    rw [pow_succ] at h; omega
  · simp only [if_neg (Nat.pos_iff_ne_zero.1 hs0), if_neg (Nat.pos_iff_ne_zero.1 hr0)] at h
    have : 2 ^ (s + 1) = 2 ^ (r + 1) := by rw [pow_succ, pow_succ] at h ⊢; omega
    have := Nat.pow_right_injective le_rfl this
    omega

lemma T_eT (s : ℕ) : ∃ u, Odd u ∧ ((T (eT s) : ℕ) : ℤ) = 2 ^ s * u := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨3, by decide, by simp [eT, T]⟩
  · refine ⟨2 * 2 ^ s - 1, ⟨2 ^ s - 1, by ring⟩, ?_⟩
    have hq := Nat.one_le_two_pow (n := s)
    have h1 : eT s = 2 * 2 ^ s - 1 := by
      simp [eT, Nat.pos_iff_ne_zero.1 hs, pow_succ]; ring_nf
    have h2 : T (eT s) = (2 * 2 ^ s - 1) * 2 ^ s := by
      rw [h1, T, show 2 * 2 ^ s - 1 + 1 = 2 * 2 ^ s by omega,
        show (2 * 2 ^ s - 1) * (2 * 2 ^ s) = 2 * ((2 * 2 ^ s - 1) * 2 ^ s) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [h2]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * 2 ^ s)]; ring

/-- **A300307 conjecture**: `a(2^n) = 2^(2^n - n)` for `n ≥ 1`. -/
theorem A300307 (n : ℕ) (hn : 1 ≤ n) : a (2 ^ n) = 2 ^ (2 ^ n - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  have hN : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  have hcard : (Icc 2 (2 ^ (m + 1))).card = 2 ^ (m + 1) - 1 := by
    simp only [Nat.card_Icc]; omega
  unfold a
  have := card_signed m (fun k => (T k : ℤ)) ⟨eT, eT_injective⟩ (fun s _ => T_eT s)
    (Icc 2 (2 ^ (m + 1))) ?_ (T 1 : ℤ) ?_
  · push_cast
    rw [this, hcard]; congr 1; omega
  · intro x hx
    simp only [mem_map, mem_range, Function.Embedding.coeFn_mk] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [mem_Icc, eT]
    split_ifs with h0
    · have := Nat.one_le_two_pow (n := m - 1); constructor <;> omega
    · have h4 : 4 ≤ 2 ^ (s + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right two_pos (by omega)
      have h5 : 2 ^ (s + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
      constructor <;> omega
  · have h6 := sum_T (2 ^ (m + 1)) Nat.one_le_two_pow
    have h7 : 2 ∣ T 1 + ∑ k ∈ Icc 2 (2 ^ (m + 1)), T k := by
      rw [hN] at h6 ⊢
      set q := 2 ^ (m - 1)
      set X := T 1 + ∑ k ∈ Icc 2 (4 * q), T k
      have : X * 6 = 8 * (q * (4 * q + 1) * (2 * q + 1)) := by rw [h6]; ring
      omega
    exact_mod_cast h7

/-! ## A300190: `1 ± 2 ± 3 ± ⋯ ± n ≡ 0 (mod n)` -/

/-- A300190(n): sign patterns `S` (the set of terms taken with a minus sign, among `2..n`)
with `n ∣ 1 ± 2 ± ⋯ ± n`. -/
def b (n : ℕ) : ℕ :=
  ((Icc 2 n).powerset.filter fun S =>
    (n : ℤ) ∣ 1 + ∑ k ∈ Icc 2 n, (if k ∈ S then -(k : ℤ) else k)).card

/-- The binary basis for the integers: `3, 2, 4, …, 2^(m-1)`. -/
def eL (s : ℕ) : ℕ := if s = 0 then 3 else 2 ^ s

lemma eL_injective : Function.Injective eL := by
  intro s r h
  unfold eL at h
  rcases Nat.eq_zero_or_pos s with rfl | hs0 <;> rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rfl
  · simp only [↓reduceIte, if_neg (Nat.pos_iff_ne_zero.1 hr0)] at h
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ] at h; omega
  · simp only [↓reduceIte, if_neg (Nat.pos_iff_ne_zero.1 hs0)] at h
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ] at h; omega
  · simp only [if_neg (Nat.pos_iff_ne_zero.1 hs0), if_neg (Nat.pos_iff_ne_zero.1 hr0)] at h
    exact Nat.pow_right_injective le_rfl h

lemma val_eL (s : ℕ) : ∃ u, Odd u ∧ ((eL s : ℕ) : ℤ) = 2 ^ s * u := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨3, by decide, by simp [eL]⟩
  · exact ⟨1, odd_one, by simp [eL, Nat.pos_iff_ne_zero.1 hs]⟩

lemma sum_id (N : ℕ) (hN : 1 ≤ N) : (1 + ∑ k ∈ Icc 2 N, k) * 2 = N * (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, add_mul, ih]
    ring

/-- **A300190 formula**: `a(2^n) = 2^(2^n - n)` for `n ≥ 2`. -/
theorem A300190 (n : ℕ) (hn : 2 ≤ n) : b (2 ^ n) = 2 ^ (2 ^ n - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
  have hcard : (Icc 2 (2 ^ (m + 1))).card = 2 ^ (m + 1) - 1 := by
    simp only [Nat.card_Icc]; omega
  unfold b
  have := card_signed m (fun k => (k : ℤ)) ⟨eL, eL_injective⟩ (fun s _ => val_eL s)
    (Icc 2 (2 ^ (m + 1))) ?_ 1 ?_
  · push_cast
    rw [this, hcard]; congr 1; omega
  · intro x hx
    simp only [mem_map, mem_range, Function.Embedding.coeFn_mk] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [mem_Icc, eL]
    split_ifs with h0
    · have := Nat.one_le_two_pow (n := m - 1); constructor <;> omega
    · have h2 : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right two_pos (by omega)
      have h5 : 2 ^ s ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
      constructor <;> omega
  · have h6 := sum_id (2 ^ (m + 1)) Nat.one_le_two_pow
    have h7 : 2 ∣ 1 + ∑ k ∈ Icc 2 (2 ^ (m + 1)), k := by
      rw [hN] at h6 ⊢
      set q := 2 ^ (m - 1)
      set X := 1 + ∑ k ∈ Icc 2 (4 * q), k
      have : X * 2 = 4 * (q * (4 * q + 1)) := by rw [h6]; ring
      omega
    have h8 := Int.natCast_dvd_natCast.2 h7
    push_cast at h8
    exact h8

end SignedSums
