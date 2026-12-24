import OMAReductions.R_oeis_a398603_R1

/-!
# Comparing finite arithmetic progressions of sums of two squares

Credit: @connoranderson. The candidate endpoints and differences are the public
OEIS A093365 and A093366 data. The positive representations below are direct
integer certificates. For length at least 22, primes 3, 7, and 11 divide the
difference of every progression of sums of two squares. This permits the
remaining comparison to concentrate on axis squares.
-/

namespace OMA.R_oeis_a398603_R1_H1_R2

open OMA.S_oeis_a398603

private def endpoint : ℕ → ℕ
  | 13 => 2225
  | 14 => 2309
  | 15 => 2393
  | 16 => 2477
  | 17 => 2561
  | 18 => 2645
  | 19 => 2729
  | 20 => 2813
  | 21 => 2897
  | 22 => 71633
  | 23 => 479581
  | 24 => 664445
  | 25 => 685697
  | 26 => 1141625
  | 27 => 1184129
  | 28 => 4281133
  | 29 => 4344889
  | 30 => 4408645
  | 31 => 25371361
  | 32 => 26143825
  | 33 => 33344305
  | 34 => 852688273
  | 35 => 1138267241
  | 36 => 3106000349
  | 37 => 3131438993
  | _ => 0

private def difference : ℕ → ℕ
  | 13 => 84
  | 14 => 84
  | 15 => 84
  | 16 => 84
  | 17 => 84
  | 18 => 84
  | 19 => 84
  | 20 => 84
  | 21 => 84
  | 22 => 2772
  | 23 => 21252
  | 24 => 21252
  | 25 => 21252
  | 26 => 42504
  | 27 => 42504
  | 28 => 63756
  | 29 => 63756
  | 30 => 63756
  | 31 => 772464
  | 32 => 772464
  | 33 => 825132
  | 34 => 12517428
  | 35 => 25034856
  | 36 => 25438644
  | 37 => 25438644
  | _ => 0


private theorem primeSquare {p v : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p^2 ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := hv
  subst v
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+w^2, by rw [hu,hw]; ring⟩

/-- A prime 3 modulo 4 divides the difference of every sufficiently long
arithmetic progression of sums of two squares. -/
theorem forcedDivisor {p a d n : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hlen : 2*p ≤ n) (hs : ∀ i < n, P1 (a + i*d)) : p ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hnd
  have hnz : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let j := (-(a : ZMod p)/(d : ZMod p)).val
  have hj : j < p := ZMod.val_lt _
  have first : p ∣ a+j*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    dsimp [j]
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hnz, add_neg_cancel]
  have hrewrite : a+(j+p)*d = (a+j*d)+p*d := by ring
  have second : p ∣ a+(j+p)*d := by
    rw [hrewrite]
    exact dvd_add first (dvd_mul_right p d)
  have f := primeSquare hp h3 (hs j (by omega)) first
  have s := primeSquare hp h3 (hs (j+p) (by omega)) second
  rw [hrewrite] at s
  have residue := (Nat.dvd_add_right f).1 s
  rw [pow_two] at residue
  exact hnd (Nat.dvd_of_mul_dvd_mul_left hp.pos residue)

private theorem forwardRep {n m d : ℕ} (hlen : d*(n-1) ≤ m)
    (hrep : ∀ i < n, P1 (m - d*i)) : ∀ j < n, P1 (m-d*(n-1)+j*d) := by
  intro j hj
  have e : m-d*(n-1)+j*d = m-d*(n-1-j) := by
    rw [Nat.mul_sub d (n-1) j, Nat.mul_comm j d]
    have := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    omega
  rw [e]
  exact hrep _ (by omega)

theorem stepMultiple {n m d : ℕ} (hn : 22 ≤ n) (hlen : d*(n-1) ≤ m)
    (hrep : ∀ i < n, P1 (m-d*i)) : 231 ∣ d := by
  have f := forwardRep hlen hrep
  have h3 := forcedDivisor (p:=3) (by decide) (by decide) (by omega : 2*3 ≤ n) f
  have h7 := forcedDivisor (p:=7) (by decide) (by decide) (by omega : 2*7 ≤ n) f
  have h11 := forcedDivisor (p:=11) (by decide) (by decide) (by omega : 2*11 ≤ n) f
  have h21 : 21 ∣ d := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
  exact (by decide : Nat.Coprime 21 11).mul_dvd_of_dvd_of_dvd h21 h11

private theorem upper13 : ∀ i < 13, P2 (2225 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper14 : ∀ i < 14, P2 (2309 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper15 : ∀ i < 15, P2 (2393 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper16 : ∀ i < 16, P2 (2477 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper17 : ∀ i < 17, P2 (2561 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper18 : ∀ i < 18, P2 (2645 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper19 : ∀ i < 19, P2 (2729 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper20 : ∀ i < 20, P2 (2813 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨2, 53, by decide, by decide, by decide⟩
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper21 : ∀ i < 21, P2 (2897 - 84*i) := by
  intro i hi
  interval_cases i
  · exact ⟨31, 44, by decide, by decide, by decide⟩
  · exact ⟨2, 53, by decide, by decide, by decide⟩
  · exact ⟨5, 52, by decide, by decide, by decide⟩
  · exact ⟨23, 46, by decide, by decide, by decide⟩
  · exact ⟨25, 44, by decide, by decide, by decide⟩
  · exact ⟨19, 46, by decide, by decide, by decide⟩
  · exact ⟨32, 37, by decide, by decide, by decide⟩
  · exact ⟨10, 47, by decide, by decide, by decide⟩
  · exact ⟨4, 47, by decide, by decide, by decide⟩
  · exact ⟨5, 46, by decide, by decide, by decide⟩
  · exact ⟨11, 44, by decide, by decide, by decide⟩
  · exact ⟨23, 38, by decide, by decide, by decide⟩
  · exact ⟨17, 40, by decide, by decide, by decide⟩
  · exact ⟨19, 38, by decide, by decide, by decide⟩
  · exact ⟨11, 40, by decide, by decide, by decide⟩
  · exact ⟨26, 31, by decide, by decide, by decide⟩
  · exact ⟨23, 32, by decide, by decide, by decide⟩
  · exact ⟨5, 38, by decide, by decide, by decide⟩
  · exact ⟨4, 37, by decide, by decide, by decide⟩
  · exact ⟨25, 26, by decide, by decide, by decide⟩
  · exact ⟨16, 31, by decide, by decide, by decide⟩

private theorem upper22 : ∀ i < 22, P2 (71633 - 2772*i) := by
  intro i hi
  interval_cases i
  · exact ⟨148, 223, by decide, by decide, by decide⟩
  · exact ⟨94, 245, by decide, by decide, by decide⟩
  · exact ⟨133, 220, by decide, by decide, by decide⟩
  · exact ⟨154, 199, by decide, by decide, by decide⟩
  · exact ⟨104, 223, by decide, by decide, by decide⟩
  · exact ⟨157, 182, by decide, by decide, by decide⟩
  · exact ⟨155, 176, by decide, by decide, by decide⟩
  · exact ⟨50, 223, by decide, by decide, by decide⟩
  · exact ⟨76, 209, by decide, by decide, by decide⟩
  · exact ⟨74, 203, by decide, by decide, by decide⟩
  · exact ⟨52, 203, by decide, by decide, by decide⟩
  · exact ⟨71, 190, by decide, by decide, by decide⟩
  · exact ⟨55, 188, by decide, by decide, by decide⟩
  · exact ⟨109, 154, by decide, by decide, by decide⟩
  · exact ⟨8, 181, by decide, by decide, by decide⟩
  · exact ⟨98, 143, by decide, by decide, by decide⟩
  · exact ⟨41, 160, by decide, by decide, by decide⟩
  · exact ⟨22, 155, by decide, by decide, by decide⟩
  · exact ⟨91, 116, by decide, by decide, by decide⟩
  · exact ⟨14, 137, by decide, by decide, by decide⟩
  · exact ⟨8, 127, by decide, by decide, by decide⟩
  · exact ⟨14, 115, by decide, by decide, by decide⟩

private theorem upper23 : ∀ i < 23, P2 (479581 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨59, 690, by decide, by decide, by decide⟩
  · exact ⟨52, 675, by decide, by decide, by decide⟩
  · exact ⟨126, 649, by decide, by decide, by decide⟩
  · exact ⟨33, 644, by decide, by decide, by decide⟩
  · exact ⟨38, 627, by decide, by decide, by decide⟩
  · exact ⟨235, 564, by decide, by decide, by decide⟩
  · exact ⟨63, 590, by decide, by decide, by decide⟩
  · exact ⟨84, 569, by decide, by decide, by decide⟩
  · exact ⟨107, 546, by decide, by decide, by decide⟩
  · exact ⟨312, 437, by decide, by decide, by decide⟩
  · exact ⟨105, 506, by decide, by decide, by decide⟩
  · exact ⟨28, 495, by decide, by decide, by decide⟩
  · exact ⟨291, 374, by decide, by decide, by decide⟩
  · exact ⟨51, 448, by decide, by decide, by decide⟩
  · exact ⟨63, 422, by decide, by decide, by decide⟩
  · exact ⟨40, 399, by decide, by decide, by decide⟩
  · exact ⟨110, 357, by decide, by decide, by decide⟩
  · exact ⟨224, 261, by decide, by decide, by decide⟩
  · exact ⟨18, 311, by decide, by decide, by decide⟩
  · exact ⟨63, 268, by decide, by decide, by decide⟩
  · exact ⟨150, 179, by decide, by decide, by decide⟩
  · exact ⟨117, 140, by decide, by decide, by decide⟩
  · exact ⟨74, 81, by decide, by decide, by decide⟩

private theorem upper24 : ∀ i < 24, P2 (664445 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨43, 814, by decide, by decide, by decide⟩
  · exact ⟨467, 652, by decide, by decide, by decide⟩
  · exact ⟨146, 775, by decide, by decide, by decide⟩
  · exact ⟨8, 775, by decide, by decide, by decide⟩
  · exact ⟨454, 611, by decide, by decide, by decide⟩
  · exact ⟨316, 677, by decide, by decide, by decide⟩
  · exact ⟨223, 698, by decide, by decide, by decide⟩
  · exact ⟨55, 716, by decide, by decide, by decide⟩
  · exact ⟨85, 698, by decide, by decide, by decide⟩
  · exact ⟨316, 611, by decide, by decide, by decide⟩
  · exact ⟨55, 670, by decide, by decide, by decide⟩
  · exact ⟨247, 608, by decide, by decide, by decide⟩
  · exact ⟨190, 611, by decide, by decide, by decide⟩
  · exact ⟨355, 512, by decide, by decide, by decide⟩
  · exact ⟨401, 454, by decide, by decide, by decide⟩
  · exact ⟨76, 583, by decide, by decide, by decide⟩
  · exact ⟨187, 538, by decide, by decide, by decide⟩
  · exact ⟨85, 544, by decide, by decide, by decide⟩
  · exact ⟨170, 503, by decide, by decide, by decide⟩
  · exact ⟨121, 496, by decide, by decide, by decide⟩
  · exact ⟨146, 467, by decide, by decide, by decide⟩
  · exact ⟨8, 467, by decide, by decide, by decide⟩
  · exact ⟨190, 401, by decide, by decide, by decide⟩
  · exact ⟨100, 407, by decide, by decide, by decide⟩

private theorem upper25 : ∀ i < 25, P2 (685697 - 21252*i) := by
  intro i hi
  interval_cases i
  · exact ⟨289, 776, by decide, by decide, by decide⟩
  · exact ⟨43, 814, by decide, by decide, by decide⟩
  · exact ⟨467, 652, by decide, by decide, by decide⟩
  · exact ⟨146, 775, by decide, by decide, by decide⟩
  · exact ⟨8, 775, by decide, by decide, by decide⟩
  · exact ⟨454, 611, by decide, by decide, by decide⟩
  · exact ⟨316, 677, by decide, by decide, by decide⟩
  · exact ⟨223, 698, by decide, by decide, by decide⟩
  · exact ⟨55, 716, by decide, by decide, by decide⟩
  · exact ⟨85, 698, by decide, by decide, by decide⟩
  · exact ⟨316, 611, by decide, by decide, by decide⟩
  · exact ⟨55, 670, by decide, by decide, by decide⟩
  · exact ⟨247, 608, by decide, by decide, by decide⟩
  · exact ⟨190, 611, by decide, by decide, by decide⟩
  · exact ⟨355, 512, by decide, by decide, by decide⟩
  · exact ⟨401, 454, by decide, by decide, by decide⟩
  · exact ⟨76, 583, by decide, by decide, by decide⟩
  · exact ⟨187, 538, by decide, by decide, by decide⟩
  · exact ⟨85, 544, by decide, by decide, by decide⟩
  · exact ⟨170, 503, by decide, by decide, by decide⟩
  · exact ⟨121, 496, by decide, by decide, by decide⟩
  · exact ⟨146, 467, by decide, by decide, by decide⟩
  · exact ⟨8, 467, by decide, by decide, by decide⟩
  · exact ⟨190, 401, by decide, by decide, by decide⟩
  · exact ⟨100, 407, by decide, by decide, by decide⟩

private theorem upper26 : ∀ i < 26, P2 (1141625 - 42504*i) := by
  intro i hi
  interval_cases i
  · exact ⟨56, 1067, by decide, by decide, by decide⟩
  · exact ⟨140, 1039, by decide, by decide, by decide⟩
  · exact ⟨704, 749, by decide, by decide, by decide⟩
  · exact ⟨8, 1007, by decide, by decide, by decide⟩
  · exact ⟨547, 820, by decide, by decide, by decide⟩
  · exact ⟨151, 952, by decide, by decide, by decide⟩
  · exact ⟨176, 925, by decide, by decide, by decide⟩
  · exact ⟨71, 916, by decide, by decide, by decide⟩
  · exact ⟨77, 892, by decide, by decide, by decide⟩
  · exact ⟨308, 815, by decide, by decide, by decide⟩
  · exact ⟨133, 836, by decide, by decide, by decide⟩
  · exact ⟨41, 820, by decide, by decide, by decide⟩
  · exact ⟨539, 584, by decide, by decide, by decide⟩
  · exact ⟨28, 767, by decide, by decide, by decide⟩
  · exact ⟨188, 715, by decide, by decide, by decide⟩
  · exact ⟨217, 676, by decide, by decide, by decide⟩
  · exact ⟨280, 619, by decide, by decide, by decide⟩
  · exact ⟨199, 616, by decide, by decide, by decide⟩
  · exact ⟨28, 613, by decide, by decide, by decide⟩
  · exact ⟨143, 560, by decide, by decide, by decide⟩
  · exact ⟨32, 539, by decide, by decide, by decide⟩
  · exact ⟨55, 496, by decide, by decide, by decide⟩
  · exact ⟨56, 451, by decide, by decide, by decide⟩
  · exact ⟨148, 377, by decide, by decide, by decide⟩
  · exact ⟨77, 340, by decide, by decide, by decide⟩
  · exact ⟨8, 281, by decide, by decide, by decide⟩

private theorem upper27 : ∀ i < 27, P2 (1184129 - 42504*i) := by
  intro i hi
  interval_cases i
  · exact ⟨473, 980, by decide, by decide, by decide⟩
  · exact ⟨56, 1067, by decide, by decide, by decide⟩
  · exact ⟨140, 1039, by decide, by decide, by decide⟩
  · exact ⟨704, 749, by decide, by decide, by decide⟩
  · exact ⟨8, 1007, by decide, by decide, by decide⟩
  · exact ⟨547, 820, by decide, by decide, by decide⟩
  · exact ⟨151, 952, by decide, by decide, by decide⟩
  · exact ⟨176, 925, by decide, by decide, by decide⟩
  · exact ⟨71, 916, by decide, by decide, by decide⟩
  · exact ⟨77, 892, by decide, by decide, by decide⟩
  · exact ⟨308, 815, by decide, by decide, by decide⟩
  · exact ⟨133, 836, by decide, by decide, by decide⟩
  · exact ⟨41, 820, by decide, by decide, by decide⟩
  · exact ⟨539, 584, by decide, by decide, by decide⟩
  · exact ⟨28, 767, by decide, by decide, by decide⟩
  · exact ⟨188, 715, by decide, by decide, by decide⟩
  · exact ⟨217, 676, by decide, by decide, by decide⟩
  · exact ⟨280, 619, by decide, by decide, by decide⟩
  · exact ⟨199, 616, by decide, by decide, by decide⟩
  · exact ⟨28, 613, by decide, by decide, by decide⟩
  · exact ⟨143, 560, by decide, by decide, by decide⟩
  · exact ⟨32, 539, by decide, by decide, by decide⟩
  · exact ⟨55, 496, by decide, by decide, by decide⟩
  · exact ⟨56, 451, by decide, by decide, by decide⟩
  · exact ⟨148, 377, by decide, by decide, by decide⟩
  · exact ⟨77, 340, by decide, by decide, by decide⟩
  · exact ⟨8, 281, by decide, by decide, by decide⟩

private theorem upper28 : ∀ i < 28, P2 (4281133 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper29 : ∀ i < 29, P2 (4344889 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨780, 1933, by decide, by decide, by decide⟩
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper30 : ∀ i < 30, P2 (4408645 - 63756*i) := by
  intro i hi
  interval_cases i
  · exact ⟨106, 2097, by decide, by decide, by decide⟩
  · exact ⟨780, 1933, by decide, by decide, by decide⟩
  · exact ⟨738, 1933, by decide, by decide, by decide⟩
  · exact ⟨304, 2031, by decide, by decide, by decide⟩
  · exact ⟨711, 1910, by decide, by decide, by decide⟩
  · exact ⟨349, 1992, by decide, by decide, by decide⟩
  · exact ⟨78, 2005, by decide, by decide, by decide⟩
  · exact ⟨232, 1977, by decide, by decide, by decide⟩
  · exact ⟨1086, 1649, by decide, by decide, by decide⟩
  · exact ⟨965, 1704, by decide, by decide, by decide⟩
  · exact ⟨186, 1933, by decide, by decide, by decide⟩
  · exact ⟨1145, 1548, by decide, by decide, by decide⟩
  · exact ⟨722, 1767, by decide, by decide, by decide⟩
  · exact ⟨531, 1816, by decide, by decide, by decide⟩
  · exact ⟨619, 1770, by decide, by decide, by decide⟩
  · exact ⟨87, 1856, by decide, by decide, by decide⟩
  · exact ⟨718, 1695, by decide, by decide, by decide⟩
  · exact ⟨272, 1803, by decide, by decide, by decide⟩
  · exact ⟨246, 1789, by decide, by decide, by decide⟩
  · exact ⟨216, 1775, by decide, by decide, by decide⟩
  · exact ⟨25, 1770, by decide, by decide, by decide⟩
  · exact ⟨925, 1488, by decide, by decide, by decide⟩
  · exact ⟨507, 1658, by decide, by decide, by decide⟩
  · exact ⟨1044, 1361, by decide, by decide, by decide⟩
  · exact ⟨74, 1695, by decide, by decide, by decide⟩
  · exact ⟨389, 1632, by decide, by decide, by decide⟩
  · exact ⟨45, 1658, by decide, by decide, by decide⟩
  · exact ⟨668, 1497, by decide, by decide, by decide⟩
  · exact ⟨186, 1609, by decide, by decide, by decide⟩
  · exact ⟨1011, 1240, by decide, by decide, by decide⟩

private theorem upper31 : ∀ i < 31, P2 (25371361 - 772464*i) := by
  intro i hi
  interval_cases i
  · exact ⟨1860, 4681, by decide, by decide, by decide⟩
  · exact ⟨3444, 3569, by decide, by decide, by decide⟩
  · exact ⟨2448, 4223, by decide, by decide, by decide⟩
  · exact ⟨2305, 4212, by decide, by decide, by decide⟩
  · exact ⟨112, 4719, by decide, by decide, by decide⟩
  · exact ⟨2304, 4025, by decide, by decide, by decide⟩
  · exact ⟨2169, 4004, by decide, by decide, by decide⟩
  · exact ⟨33, 4468, by decide, by decide, by decide⟩
  · exact ⟨335, 4368, by decide, by decide, by decide⟩
  · exact ⟨496, 4263, by decide, by decide, by decide⟩
  · exact ⟨364, 4185, by decide, by decide, by decide⟩
  · exact ⟨1001, 3984, by decide, by decide, by decide⟩
  · exact ⟨2532, 3113, by decide, by decide, by decide⟩
  · exact ⟨2760, 2777, by decide, by decide, by decide⟩
  · exact ⟨852, 3719, by decide, by decide, by decide⟩
  · exact ⟨1545, 3376, by decide, by decide, by decide⟩
  · exact ⟨1876, 3081, by decide, by decide, by decide⟩
  · exact ⟨1127, 3312, by decide, by decide, by decide⟩
  · exact ⟨1945, 2772, by decide, by decide, by decide⟩
  · exact ⟨924, 3137, by decide, by decide, by decide⟩
  · exact ⟨1080, 2959, by decide, by decide, by decide⟩
  · exact ⟨71, 3024, by decide, by decide, by decide⟩
  · exact ⟨1913, 2172, by decide, by decide, by decide⟩
  · exact ⟨1640, 2217, by decide, by decide, by decide⟩
  · exact ⟨649, 2532, by decide, by decide, by decide⟩
  · exact ⟨985, 2256, by decide, by decide, by decide⟩
  · exact ⟨831, 2144, by decide, by decide, by decide⟩
  · exact ⟨233, 2112, by decide, by decide, by decide⟩
  · exact ⟨945, 1688, by decide, by decide, by decide⟩
  · exact ⟨264, 1703, by decide, by decide, by decide⟩
  · exact ⟨100, 1479, by decide, by decide, by decide⟩

private theorem upper32 : ∀ i < 32, P2 (26143825 - 772464*i) := by
  intro i hi
  interval_cases i
  · exact ⟨516, 5087, by decide, by decide, by decide⟩
  · exact ⟨1860, 4681, by decide, by decide, by decide⟩
  · exact ⟨3444, 3569, by decide, by decide, by decide⟩
  · exact ⟨2448, 4223, by decide, by decide, by decide⟩
  · exact ⟨2305, 4212, by decide, by decide, by decide⟩
  · exact ⟨112, 4719, by decide, by decide, by decide⟩
  · exact ⟨2304, 4025, by decide, by decide, by decide⟩
  · exact ⟨2169, 4004, by decide, by decide, by decide⟩
  · exact ⟨33, 4468, by decide, by decide, by decide⟩
  · exact ⟨335, 4368, by decide, by decide, by decide⟩
  · exact ⟨496, 4263, by decide, by decide, by decide⟩
  · exact ⟨364, 4185, by decide, by decide, by decide⟩
  · exact ⟨1001, 3984, by decide, by decide, by decide⟩
  · exact ⟨2532, 3113, by decide, by decide, by decide⟩
  · exact ⟨2760, 2777, by decide, by decide, by decide⟩
  · exact ⟨852, 3719, by decide, by decide, by decide⟩
  · exact ⟨1545, 3376, by decide, by decide, by decide⟩
  · exact ⟨1876, 3081, by decide, by decide, by decide⟩
  · exact ⟨1127, 3312, by decide, by decide, by decide⟩
  · exact ⟨1945, 2772, by decide, by decide, by decide⟩
  · exact ⟨924, 3137, by decide, by decide, by decide⟩
  · exact ⟨1080, 2959, by decide, by decide, by decide⟩
  · exact ⟨71, 3024, by decide, by decide, by decide⟩
  · exact ⟨1913, 2172, by decide, by decide, by decide⟩
  · exact ⟨1640, 2217, by decide, by decide, by decide⟩
  · exact ⟨649, 2532, by decide, by decide, by decide⟩
  · exact ⟨985, 2256, by decide, by decide, by decide⟩
  · exact ⟨831, 2144, by decide, by decide, by decide⟩
  · exact ⟨233, 2112, by decide, by decide, by decide⟩
  · exact ⟨945, 1688, by decide, by decide, by decide⟩
  · exact ⟨264, 1703, by decide, by decide, by decide⟩
  · exact ⟨100, 1479, by decide, by decide, by decide⟩

private theorem upper33 : ∀ i < 33, P2 (33344305 - 825132*i) := by
  intro i hi
  interval_cases i
  · exact ⟨1692, 5521, by decide, by decide, by decide⟩
  · exact ⟨1087, 5598, by decide, by decide, by decide⟩
  · exact ⟨2595, 4996, by decide, by decide, by decide⟩
  · exact ⟨1395, 5378, by decide, by decide, by decide⟩
  · exact ⟨156, 5479, by decide, by decide, by decide⟩
  · exact ⟨1198, 5271, by decide, by decide, by decide⟩
  · exact ⟨77, 5328, by decide, by decide, by decide⟩
  · exact ⟨2059, 4830, by decide, by decide, by decide⟩
  · exact ⟨343, 5160, by decide, by decide, by decide⟩
  · exact ⟨1274, 4929, by decide, by decide, by decide⟩
  · exact ⟨2091, 4552, by decide, by decide, by decide⟩
  · exact ⟨1027, 4818, by decide, by decide, by decide⟩
  · exact ⟨2345, 4236, by decide, by decide, by decide⟩
  · exact ⟨758, 4695, by decide, by decide, by decide⟩
  · exact ⟨604, 4629, by decide, by decide, by decide⟩
  · exact ⟨581, 4542, by decide, by decide, by decide⟩
  · exact ⟨7, 4488, by decide, by decide, by decide⟩
  · exact ⟨2015, 3906, by decide, by decide, by decide⟩
  · exact ⟨923, 4200, by decide, by decide, by decide⟩
  · exact ⟨691, 4146, by decide, by decide, by decide⟩
  · exact ⟨84, 4103, by decide, by decide, by decide⟩
  · exact ⟨23, 4002, by decide, by decide, by decide⟩
  · exact ⟨2576, 2925, by decide, by decide, by decide⟩
  · exact ⟨2485, 2862, by decide, by decide, by decide⟩
  · exact ⟨1076, 3519, by decide, by decide, by decide⟩
  · exact ⟨1233, 3346, by decide, by decide, by decide⟩
  · exact ⟨1252, 3213, by decide, by decide, by decide⟩
  · exact ⟨1750, 2829, by decide, by decide, by decide⟩
  · exact ⟨1353, 2900, by decide, by decide, by decide⟩
  · exact ⟨946, 2919, by decide, by decide, by decide⟩
  · exact ⟨131, 2928, by decide, by decide, by decide⟩
  · exact ⟨362, 2763, by decide, by decide, by decide⟩
  · exact ⟨1041, 2420, by decide, by decide, by decide⟩

private theorem upper34 : ∀ i < 34, P2 (852688273 - 12517428*i) := by
  intro i hi
  interval_cases i
  · exact ⟨16383, 24172, by decide, by decide, by decide⟩
  · exact ⟨522, 28981, by decide, by decide, by decide⟩
  · exact ⟨10419, 26816, by decide, by decide, by decide⟩
  · exact ⟨183, 28550, by decide, by decide, by decide⟩
  · exact ⟨6969, 27460, by decide, by decide, by decide⟩
  · exact ⟨5517, 27562, by decide, by decide, by decide⟩
  · exact ⟨2019, 27812, by decide, by decide, by decide⟩
  · exact ⟨774, 27649, by decide, by decide, by decide⟩
  · exact ⟨185, 27432, by decide, by decide, by decide⟩
  · exact ⟨12645, 24086, by decide, by decide, by decide⟩
  · exact ⟨3907, 26688, by decide, by decide, by decide⟩
  · exact ⟨9607, 24954, by decide, by decide, by decide⟩
  · exact ⟨9201, 24856, by decide, by decide, by decide⟩
  · exact ⟨12678, 23005, by decide, by decide, by decide⟩
  · exact ⟨8716, 24525, by decide, by decide, by decide⟩
  · exact ⟨11423, 23118, by decide, by decide, by decide⟩
  · exact ⟨1380, 25505, by decide, by decide, by decide⟩
  · exact ⟨12261, 22126, by decide, by decide, by decide⟩
  · exact ⟨6320, 24237, by decide, by decide, by decide⟩
  · exact ⟨15625, 19254, by decide, by decide, by decide⟩
  · exact ⟨8807, 22908, by decide, by decide, by decide⟩
  · exact ⟨1546, 24237, by decide, by decide, by decide⟩
  · exact ⟨2691, 23876, by decide, by decide, by decide⟩
  · exact ⟨6070, 22977, by decide, by decide, by decide⟩
  · exact ⟨9799, 21360, by decide, by decide, by decide⟩
  · exact ⟨3258, 23003, by decide, by decide, by decide⟩
  · exact ⟨3604, 22677, by decide, by decide, by decide⟩
  · exact ⟨3126, 22471, by decide, by decide, by decide⟩
  · exact ⟨2295, 22292, by decide, by decide, by decide⟩
  · exact ⟨4365, 21694, by decide, by decide, by decide⟩
  · exact ⟨4988, 21267, by decide, by decide, by decide⟩
  · exact ⟨6318, 20609, by decide, by decide, by decide⟩
  · exact ⟨3756, 20929, by decide, by decide, by decide⟩
  · exact ⟨843, 20950, by decide, by decide, by decide⟩

private theorem upper35 : ∀ i < 35, P2 (1138267241 - 25034856*i) := by
  intro i hi
  interval_cases i
  · exact ⟨16621, 29360, by decide, by decide, by decide⟩
  · exact ⟨2368, 33281, by decide, by decide, by decide⟩
  · exact ⟨9923, 31460, by decide, by decide, by decide⟩
  · exact ⟨14872, 29017, by decide, by decide, by decide⟩
  · exact ⟨8564, 31061, by decide, by decide, by decide⟩
  · exact ⟨10231, 30140, by decide, by decide, by decide⟩
  · exact ⟨2816, 31307, by decide, by decide, by decide⟩
  · exact ⟨6793, 30280, by decide, by decide, by decide⟩
  · exact ⟨15053, 26672, by decide, by decide, by decide⟩
  · exact ⟨17204, 24839, by decide, by decide, by decide⟩
  · exact ⟨2084, 29725, by decide, by decide, by decide⟩
  · exact ⟨935, 29360, by decide, by decide, by decide⟩
  · exact ⟨17020, 23413, by decide, by decide, by decide⟩
  · exact ⟨4972, 28073, by decide, by decide, by decide⟩
  · exact ⟨6451, 27316, by decide, by decide, by decide⟩
  · exact ⟨5924, 26975, by decide, by decide, by decide⟩
  · exact ⟨6317, 26416, by decide, by decide, by decide⟩
  · exact ⟨14017, 22720, by decide, by decide, by decide⟩
  · exact ⟨5668, 25603, by decide, by decide, by decide⟩
  · exact ⟨1991, 25664, by decide, by decide, by decide⟩
  · exact ⟨11261, 22600, by decide, by decide, by decide⟩
  · exact ⟨1361, 24712, by decide, by decide, by decide⟩
  · exact ⟨10180, 21997, by decide, by decide, by decide⟩
  · exact ⟨5143, 23152, by decide, by decide, by decide⟩
  · exact ⟨2419, 23056, by decide, by decide, by decide⟩
  · exact ⟨1279, 22600, by decide, by decide, by decide⟩
  · exact ⟨4037, 21704, by decide, by decide, by decide⟩
  · exact ⟨13648, 16615, by decide, by decide, by decide⟩
  · exact ⟨1867, 20828, by decide, by decide, by decide⟩
  · exact ⟨8041, 18644, by decide, by decide, by decide⟩
  · exact ⟨2860, 19469, by decide, by decide, by decide⟩
  · exact ⟨88, 19031, by decide, by decide, by decide⟩
  · exact ⟨8440, 16307, by decide, by decide, by decide⟩
  · exact ⟨368, 17663, by decide, by decide, by decide⟩
  · exact ⟨7024, 15419, by decide, by decide, by decide⟩

private theorem upper36 : ∀ i < 36, P2 (3106000349 - 25438644*i) := by
  intro i hi
  interval_cases i
  · exact ⟨26885, 48818, by decide, by decide, by decide⟩
  · exact ⟨448, 55501, by decide, by decide, by decide⟩
  · exact ⟨3031, 55190, by decide, by decide, by decide⟩
  · exact ⟨19009, 51656, by decide, by decide, by decide⟩
  · exact ⟨38147, 39358, by decide, by decide, by decide⟩
  · exact ⟨37648, 39515, by decide, by decide, by decide⟩
  · exact ⟨2159, 54302, by decide, by decide, by decide⟩
  · exact ⟨8396, 53455, by decide, by decide, by decide⟩
  · exact ⟨21746, 49291, by decide, by decide, by decide⟩
  · exact ⟨22627, 48632, by decide, by decide, by decide⟩
  · exact ⟨25322, 47015, by decide, by decide, by decide⟩
  · exact ⟨17812, 50089, by decide, by decide, by decide⟩
  · exact ⟨7315, 52414, by decide, by decide, by decide⟩
  · exact ⟨24244, 46771, by decide, by decide, by decide⟩
  · exact ⟨7087, 51958, by decide, by decide, by decide⟩
  · exact ⟨9980, 51233, by decide, by decide, by decide⟩
  · exact ⟨6821, 51502, by decide, by decide, by decide⟩
  · exact ⟨15124, 49445, by decide, by decide, by decide⟩
  · exact ⟨15566, 49049, by decide, by decide, by decide⟩
  · exact ⟨2023, 51172, by decide, by decide, by decide⟩
  · exact ⟨10, 50963, by decide, by decide, by decide⟩
  · exact ⟨8960, 49915, by decide, by decide, by decide⟩
  · exact ⟨8390, 49759, by decide, by decide, by decide⟩
  · exact ⟨18631, 46624, by decide, by decide, by decide⟩
  · exact ⟨19093, 46162, by decide, by decide, by decide⟩
  · exact ⟨800, 49693, by decide, by decide, by decide⟩
  · exact ⟨5863, 49094, by decide, by decide, by decide⟩
  · exact ⟨12215, 47644, by decide, by decide, by decide⟩
  · exact ⟨14179, 46826, by decide, by decide, by decide⟩
  · exact ⟨5717, 48328, by decide, by decide, by decide⟩
  · exact ⟨3185, 48298, by decide, by decide, by decide⟩
  · exact ⟨3713, 47996, by decide, by decide, by decide⟩
  · exact ⟨20779, 43130, by decide, by decide, by decide⟩
  · exact ⟨13744, 45581, by decide, by decide, by decide⟩
  · exact ⟨30217, 36442, by decide, by decide, by decide⟩
  · exact ⟨29972, 36295, by decide, by decide, by decide⟩

private theorem upper37 : ∀ i < 37, P2 (3131438993 - 25438644*i) := by
  intro i hi
  interval_cases i
  · exact ⟨7807, 55412, by decide, by decide, by decide⟩
  · exact ⟨26885, 48818, by decide, by decide, by decide⟩
  · exact ⟨448, 55501, by decide, by decide, by decide⟩
  · exact ⟨3031, 55190, by decide, by decide, by decide⟩
  · exact ⟨19009, 51656, by decide, by decide, by decide⟩
  · exact ⟨38147, 39358, by decide, by decide, by decide⟩
  · exact ⟨37648, 39515, by decide, by decide, by decide⟩
  · exact ⟨2159, 54302, by decide, by decide, by decide⟩
  · exact ⟨8396, 53455, by decide, by decide, by decide⟩
  · exact ⟨21746, 49291, by decide, by decide, by decide⟩
  · exact ⟨22627, 48632, by decide, by decide, by decide⟩
  · exact ⟨25322, 47015, by decide, by decide, by decide⟩
  · exact ⟨17812, 50089, by decide, by decide, by decide⟩
  · exact ⟨7315, 52414, by decide, by decide, by decide⟩
  · exact ⟨24244, 46771, by decide, by decide, by decide⟩
  · exact ⟨7087, 51958, by decide, by decide, by decide⟩
  · exact ⟨9980, 51233, by decide, by decide, by decide⟩
  · exact ⟨6821, 51502, by decide, by decide, by decide⟩
  · exact ⟨15124, 49445, by decide, by decide, by decide⟩
  · exact ⟨15566, 49049, by decide, by decide, by decide⟩
  · exact ⟨2023, 51172, by decide, by decide, by decide⟩
  · exact ⟨10, 50963, by decide, by decide, by decide⟩
  · exact ⟨8960, 49915, by decide, by decide, by decide⟩
  · exact ⟨8390, 49759, by decide, by decide, by decide⟩
  · exact ⟨18631, 46624, by decide, by decide, by decide⟩
  · exact ⟨19093, 46162, by decide, by decide, by decide⟩
  · exact ⟨800, 49693, by decide, by decide, by decide⟩
  · exact ⟨5863, 49094, by decide, by decide, by decide⟩
  · exact ⟨12215, 47644, by decide, by decide, by decide⟩
  · exact ⟨14179, 46826, by decide, by decide, by decide⟩
  · exact ⟨5717, 48328, by decide, by decide, by decide⟩
  · exact ⟨3185, 48298, by decide, by decide, by decide⟩
  · exact ⟨3713, 47996, by decide, by decide, by decide⟩
  · exact ⟨20779, 43130, by decide, by decide, by decide⟩
  · exact ⟨13744, 45581, by decide, by decide, by decide⟩
  · exact ⟨30217, 36442, by decide, by decide, by decide⟩
  · exact ⟨29972, 36295, by decide, by decide, by decide⟩

private theorem witnessed (n : ℕ) (hlo : 13 ≤ n) (hhi : n ≤ 37) :
    0 < difference n ∧ difference n*(n-1) ≤ endpoint n ∧
    ∀ i < n, P2 (endpoint n - difference n*i) := by
  interval_cases n
  · exact ⟨by decide, by decide, upper13⟩
  · exact ⟨by decide, by decide, upper14⟩
  · exact ⟨by decide, by decide, upper15⟩
  · exact ⟨by decide, by decide, upper16⟩
  · exact ⟨by decide, by decide, upper17⟩
  · exact ⟨by decide, by decide, upper18⟩
  · exact ⟨by decide, by decide, upper19⟩
  · exact ⟨by decide, by decide, upper20⟩
  · exact ⟨by decide, by decide, upper21⟩
  · exact ⟨by decide, by decide, upper22⟩
  · exact ⟨by decide, by decide, upper23⟩
  · exact ⟨by decide, by decide, upper24⟩
  · exact ⟨by decide, by decide, upper25⟩
  · exact ⟨by decide, by decide, upper26⟩
  · exact ⟨by decide, by decide, upper27⟩
  · exact ⟨by decide, by decide, upper28⟩
  · exact ⟨by decide, by decide, upper29⟩
  · exact ⟨by decide, by decide, upper30⟩
  · exact ⟨by decide, by decide, upper31⟩
  · exact ⟨by decide, by decide, upper32⟩
  · exact ⟨by decide, by decide, upper33⟩
  · exact ⟨by decide, by decide, upper34⟩
  · exact ⟨by decide, by decide, upper35⟩
  · exact ⟨by decide, by decide, upper36⟩
  · exact ⟨by decide, by decide, upper37⟩

/-- Exact lower bounds on endpoints in the first range. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 30 → ∀ m d : ℕ, 0 < d →
  d*(n-1) ≤ m → (∀ i < n, P1 (m-d*i)) → endpoint n ≤ m

/-- In the remaining range a progression below the positive endpoint cannot
contain an axis square with no positive-coordinate representation. Only steps
that are multiples of 231 need be considered. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → n ≤ 37 → ∀ m k : ℕ, 0 < k →
  (231*k)*(n-1) ≤ m → m < endpoint n → (∀ i < n, P1 (m-(231*k)*i)) →
  ¬ ∃ i t : ℕ, i < n ∧ m-(231*k)*i = t^2 ∧ ¬ P2 (t^2)

theorem main : H1 → H2 → OMA.R_oeis_a398603_R1.H1 := by
  intro early late n hn hmax m d hd hlen hrep
  by_cases clean : ∀ i < n, P2 (m-d*i)
  · exact ⟨m,d,le_rfl,hd,hlen,clean⟩
  have hb : endpoint n ≤ m := by
    by_cases small : n ≤ 30
    · exact early n hn small m d hd hlen hrep
    · by_contra! smaller
      obtain ⟨k, hk⟩ := stepMultiple (by omega : 22 ≤ n) hlen hrep
      subst d
      have hbad := late n (by omega) hmax m k (by omega) hlen smaller hrep
      push Not at clean
      obtain ⟨i,hi,hp⟩ := clean
      obtain ⟨x,y,hxy⟩ := hrep i hi
      have hsq : ∃ t : ℕ, m-231*k*i=t^2 := by
        by_cases hx : x=0
        · exact ⟨y,by simpa [hx] using hxy.symm⟩
        by_cases hy : y=0
        · exact ⟨x,by simpa [hy] using hxy.symm⟩
        exact (hp ⟨x,y,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,hxy⟩).elim
      obtain ⟨t,ht⟩ := hsq
      exact hbad ⟨i,t,hi,ht,ht ▸ hp⟩
  obtain ⟨hd',hlen',cert⟩ := witnessed n hn hmax
  exact ⟨endpoint n,difference n,hb,hd',hlen',cert⟩

end OMA.R_oeis_a398603_R1_H1_R2
