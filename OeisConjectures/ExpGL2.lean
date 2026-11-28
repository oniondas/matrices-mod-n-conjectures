import Mathlib

/-!
# A327568: the exponent of `GL(2, ZMod (p^e))` is `(p^2 - 1) * p^e`

Upper bound: over `F_p` the characteristic polynomial `χ` of any `2×2` matrix divides
`(X^(p^2) - X)^2`, so `(M^(p^2) - M)^2 = 0`, hence `M^(p^3) = M^p`; the kernel of reduction
`GL₂(ZMod p^e) → GL₂(F_p)` has exponent dividing `p^(e-1)`.
Lower bound: the unipotent `[[1,1],[0,1]]` has order `p^e`, and a lift of a Singer cycle
(multiplication by a generator of `F_{p^2}ˣ`) has order divisible by `p^2 - 1`.
-/

namespace ExpGL2

open Polynomial Matrix

variable (p : ℕ) [hp : Fact p.Prime]

/-- Over `F_p`, every monic quadratic divides `(X^(p^2) - X)^2`. -/
lemma quad_dvd (χ : (ZMod p)[X]) (hm : χ.Monic) (hd : χ.natDegree = 2) :
    χ ∣ (X ^ (p ^ 2) - X) ^ 2 := by
  have hroot : ∀ a : ZMod p, X - C a ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) := by
    intro a
    rw [dvd_iff_isRoot]
    simp [IsRoot, pow_succ, pow_mul, ZMod.pow_card]
  by_cases hirr : Irreducible χ
  · haveI := Fact.mk hirr
    let b := AdjoinRoot.powerBasisAux' hm
    have : Module.Finite (ZMod p) (AdjoinRoot χ) := Module.Finite.of_basis b
    have : Finite (AdjoinRoot χ) := Module.finite_of_finite (ZMod p)
    let _ : Fintype (AdjoinRoot χ) := Fintype.ofFinite _
    have hcard : Fintype.card (AdjoinRoot χ) = p ^ 2 := by
      rw [Module.card_fintype b, ZMod.card, Fintype.card_fin, hd]
    have h1 : (AdjoinRoot.root χ) ^ (p ^ 2) = AdjoinRoot.root χ := by
      rw [← hcard]; exact FiniteField.pow_card _
    have : χ ∣ (X ^ (p ^ 2) - X : (ZMod p)[X]) := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      simp [h1]
    exact this.trans (dvd_pow_self _ two_ne_zero)
  · obtain ⟨a, ha⟩ : ∃ a, IsRoot χ a := by
      by_contra h
      push_neg at h
      exact hirr (irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hd]; decide) h)
    set q := χ /ₘ (X - C a)
    have hq : (X - C a) * q = χ := mul_divByMonic_eq_iff_isRoot.2 ha
    have hqm : q.Monic := (monic_X_sub_C a).of_mul_monic_left (by rw [hq]; exact hm)
    have hqd : q.natDegree = 1 := by
      have := congrArg natDegree hq
      rw [(monic_X_sub_C a).natDegree_mul hqm, natDegree_X_sub_C, hd] at this
      omega
    have hqe : q = X - C (-q.coeff 0) := by
      rw [eq_X_add_C_of_natDegree_le_one hqd.le]
      have : q.coeff 1 = 1 := by rw [← hqd]; exact hqm.leadingCoeff
      rw [this]; simp [sub_eq_add_neg]
    rw [← hq, hqe, sq]
    exact mul_dvd_mul (hroot a) (hroot _)

/-- `M^(p^3) = M^p` for every `2×2` matrix over `F_p`. -/
lemma pow_cube (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : M ^ (p ^ 3) = M ^ p := by
  have h := quad_dvd p M.charpoly M.charpoly_monic (by simp)
  obtain ⟨r, hr⟩ := h
  have h0 : (M ^ (p ^ 2) - M) ^ 2 = 0 := by
    have := congrArg (aeval M) hr
    rw [map_mul, aeval_self_charpoly, zero_mul] at this
    simpa using this
  have hc : Commute (M ^ (p ^ 2)) M := (Commute.refl M).pow_left _
  have := sub_pow_char_of_commute (p := p) hc
  rw [← pow_mul, ← pow_succ] at this
  have h2 : (M ^ (p ^ 2) - M) ^ p = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
    have : (M ^ (p ^ 2) - M) ^ p = (M ^ (p ^ 2) - M) ^ k * (M ^ (p ^ 2) - M) ^ 2 := by
      rw [← pow_add, ← hk]
    rw [this, h0, mul_zero]
  rw [h2] at this
  exact (sub_eq_zero.1 this.symm)

/-! ### Kernel of reduction -/

section kernel

variable {A : Type*} [Ring A]

lemma pow_one_add_mul (c W : A) (i : ℕ) : ∃ T, (1 + c * W) ^ i = 1 + c * T := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨W + T + T * c * W, by rw [pow_succ, hT]; noncomm_ring⟩

/-- `(1 + p^j W)^p = 1 + p^(j+1) W'` for `j ≥ 1` (geometric-sum trick). -/
lemma step (q j : ℕ) (hj : 1 ≤ j) (W : A) :
    ∃ W', (1 + (q : A) ^ j * W) ^ q = 1 + (q : A) ^ (j + 1) * W' := by
  set c : A := (q : A) ^ j
  have hc : ∀ y : A, Commute c y := fun y => (Nat.cast_commute q y).pow_left j
  have hT : ∀ i, ∃ T, (1 + c * W) ^ i = 1 + c * T := pow_one_add_mul c W
  choose T hT using hT
  have hgeom := geom_sum_mul (1 + c * W) q
  simp only [hT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, add_sub_cancel_left] at hgeom
  refine ⟨W + (q : A) ^ (j - 1) * ((∑ i ∈ Finset.range q, T i) * W), ?_⟩
  have hcq : c * c = (q : A) ^ (j + 1) * (q : A) ^ (j - 1) := by
    simp only [c, ← pow_add]; congr 1; omega
  set S := ∑ i ∈ Finset.range q, T i
  have : (1 + c * W) ^ q = 1 + ((q : A) + c * S) * (c * W) := by
    rw [hgeom, hT q]
  have e1 : (q : A) * (c * W) = (q : A) ^ (j + 1) * W := by
    rw [← mul_assoc, pow_succ']
  have e2 : (c * S) * (c * W) = (q : A) ^ (j + 1) * ((q : A) ^ (j - 1) * (S * W)) := by
    rw [mul_assoc, ← mul_assoc S c W, ← (hc S).eq, mul_assoc c S W, ← mul_assoc c c, hcq,
      mul_assoc]
  rw [this, add_mul, e1, e2, mul_add]

lemma pow_pow_one_add (q : ℕ) (W : A) :
    ∀ k : ℕ, ∃ W', (1 + (q : A) * W) ^ (q ^ k) = 1 + (q : A) ^ (k + 1) * W' := by
  intro k
  induction k with
  | zero => exact ⟨W, by simp⟩
  | succ k ih =>
    obtain ⟨W', hW'⟩ := ih
    obtain ⟨W'', h⟩ := step q (k + 1) (by omega) W'
    exact ⟨W'', by rw [pow_succ, pow_mul, hW', h]⟩

end kernel

/-! ### Upper bound -/

/-- `2×2` matrices over `ZMod n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)

lemma pow_eq_one (e : ℕ) (he : 1 ≤ e) (g : GL (Fin 2) (ZMod (p ^ e))) :
    g ^ ((p ^ 2 - 1) * p ^ e) = 1 := by
  have hp2 := hp.out.two_le
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  let π : Mat (p ^ e) →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (ZMod.castHom hdvd (ZMod p)).mapMatrix
  let u : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ := Units.map π.toMonoidHom g
  have hu : u ^ ((p ^ 2 - 1) * p) = 1 := by
    have h := pow_cube p (u : Matrix (Fin 2) (Fin 2) (ZMod p))
    have h3 : p ^ 3 = (p ^ 2 - 1) * p + p := by
      have : 1 ≤ p ^ 2 := Nat.one_le_two_pow.trans (Nat.pow_le_pow_left hp2 2)
      zify [this]; ring
    rw [h3, pow_add] at h
    have h' : u ^ ((p ^ 2 - 1) * p) * u ^ p = 1 * u ^ p := by
      ext1; simpa using h
    exact mul_right_cancel h'
  set M : Mat (p ^ e) := (g : Mat (p ^ e))
  set Y : Mat (p ^ e) := M ^ ((p ^ 2 - 1) * p)
  have hY : π Y = 1 := by
    have := congrArg Units.val hu
    simpa [u, Y, M] using this
  -- `Y ≡ 1 (mod p)` entrywise
  have hent : ∀ i j, (p : ZMod (p ^ e)) ∣ (Y - 1) i j := by
    intro i j
    have h0 : ZMod.castHom hdvd (ZMod p) ((Y - 1) i j) = 0 := by
      have hπ : π (Y - 1) = 0 := by rw [map_sub, hY, map_one, sub_self]
      have := congrArg (fun N => N i j) hπ
      simp only [π, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
      exact this
    set x := (Y - 1) i j
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨w, hw⟩ := h0
    refine ⟨(w : ZMod (p ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hw]; push_cast; ring
  choose w hw using hent
  have hYW : Y = 1 + (p : Mat (p ^ e)) * Matrix.of w := by
    ext i j
    have := hw i j
    simp only [Matrix.sub_apply] at this
    have hm : ((p : Mat (p ^ e)) * Matrix.of w) i j = p * w i j := by
      rw [show (p : Mat (p ^ e)) = Matrix.diagonal (fun _ => (p : ZMod (p ^ e))) from
        (Matrix.diagonal_natCast' _).symm, Matrix.diagonal_mul, Matrix.of_apply]
    rw [Matrix.add_apply, hm, ← this]; ring
  obtain ⟨W', hW'⟩ := pow_pow_one_add (A := Mat (p ^ e)) p (Matrix.of w) (e - 1)
  have hpe : (p : Mat (p ^ e)) ^ (e - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel he, ← Nat.cast_pow]
    simp
  ext1
  rw [Units.val_pow_eq_pow_val, Units.val_one, show (p ^ 2 - 1) * p ^ e =
    (p ^ 2 - 1) * p * p ^ (e - 1) by
      rw [mul_assoc, ← pow_succ']; congr 2; omega, pow_mul]
  change Y ^ (p ^ (e - 1)) = 1
  rw [hYW, hW', hpe, zero_mul, add_zero]

/-! ### Lower bound -/

/-- The unipotent matrix `[[1,1],[0,1]]`. -/
def J (n : ℕ) : Mat n := !![1, 1; 0, 1]

lemma J_pow (n k : ℕ) : J n ^ k = !![1, (k : ZMod n); 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, J]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma orderOf_J (e : ℕ) (he : 1 ≤ e) : orderOf (J (p ^ e)) = p ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  apply orderOf_eq_prime_pow
  · intro h
    rw [J_pow] at h
    have := congrArg (fun N => N 0 1) h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      at this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (pow_pos hp.out.pos _) this
    have := Nat.pow_lt_pow_right hp.out.one_lt (show d < d + 1 by omega)
    omega
  · rw [J_pow, ZMod.natCast_self]
    ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma isUnit_J (n : ℕ) : IsUnit (J n) := by
  rw [Matrix.isUnit_iff_isUnit_det]; simp [J, Matrix.det_fin_two]

/-- A matrix over `F_p` of multiplicative order `p^2 - 1` (a Singer cycle). -/
lemma exists_singer : ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), IsUnit S ∧ orderOf S = p ^ 2 - 1 := by
  let K := GaloisField p 2
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hcard : Nat.card Kˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, GaloisField.card p 2 two_ne_zero]
  let b : Module.Basis (Fin 2) (ZMod p) K :=
    Module.finBasisOfFinrankEq (ZMod p) K (GaloisField.finrank p two_ne_zero)
  let L := Algebra.leftMulMatrix b
  refine ⟨L g, (g.isUnit.map L), ?_⟩
  have h := orderOf_injective (MonoidHom.ofClass L) (Algebra.leftMulMatrix_injective b)
    (g : K)
  rw [show L (g : K) = MonoidHom.ofClass L (g : K) from rfl, h, orderOf_units, hg, hcard]

/-- A327568(n): the exponent of `GL(2, ZMod n)`. -/
noncomputable def a (n : ℕ) : ℕ := Monoid.exponent (GL (Fin 2) (ZMod n))

/-- **A327568 conjecture.** `exp GL(2, ZMod (p^e)) = (p^2 - 1) * p^e` for `e ≥ 1`. -/
theorem A327568 (e : ℕ) (he : 1 ≤ e) : a (p ^ e) = (p ^ 2 - 1) * p ^ e := by
  have hp2 := hp.out.two_le
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  let π : Mat (p ^ e) →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (ZMod.castHom hdvd (ZMod p)).mapMatrix
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (pow_eq_one p e he)
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    intro h
    have h1 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self (Nat.one_le_two_pow.trans (Nat.pow_le_pow_left hp2 2))] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  · -- Singer cycle, lifted
    obtain ⟨S, hSu, hS⟩ := exists_singer p
    let T : Mat (p ^ e) := Matrix.of fun i j => ((S i j).val : ZMod (p ^ e))
    have hT : π T = S := by
      ext i j
      simp [π, T]
    have hTu : IsUnit T := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd : IsUnit (π T).det := by rw [hT]; exact (Matrix.isUnit_iff_isUnit_det S).1 hSu
      rw [← RingHom.map_det] at hd
      rw [← ZMod.natCast_zmod_val T.det,
        ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)]
      intro hdv
      apply hd.ne_zero
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact hdv
    have h1 : p ^ 2 - 1 ∣ orderOf T := by
      rw [← hS, ← hT]
      exact orderOf_map_dvd π.toMonoidHom T
    rw [← hTu.unit_spec, orderOf_units] at h1
    exact h1.trans (Monoid.order_dvd_exponent _)
  · have := Monoid.order_dvd_exponent (isUnit_J (p ^ e)).unit
    rw [← orderOf_units, IsUnit.unit_spec, orderOf_J p e he] at this
    exact this

end ExpGL2
