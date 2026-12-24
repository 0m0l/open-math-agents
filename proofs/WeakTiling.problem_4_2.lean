import FormalConjectures.Paper.WeakTiling

open Polynomial Finset
open scoped Polynomial

namespace Weak42Hour2

/-- Cleared cyclic mask equation for one period of length N. -/
def CyclicMask (N D : ℕ) (A W : ℤ[X]) : Prop :=
  X ^ N - 1 ∣ A * W - C (D : ℤ) * ∑ i ∈ range N, X ^ i

theorem forced_factor {N D d : ℕ} {A W : ℤ[X]} (hd : 1 < d) (hdN : d ∣ N)
    (hrow : CyclicMask N D A W) (hA : ¬cyclotomic d ℤ ∣ A) :
    cyclotomic d ℤ ∣ W := by
  have hg := cyclotomic_dvd_geom_sum_of_dvd ℤ hdN (by omega : d ≠ 1)
  have hmod : cyclotomic d ℤ ∣ (X ^ N - 1 : ℤ[X]) := by
    rw [← geom_sum_mul]
    exact dvd_mul_of_dvd_left hg _
  have hx := hmod.trans hrow
  have hconstant := dvd_mul_of_dvd_right hg (C (D : ℤ))
  have hprod := (dvd_add hx hconstant)
  rw [sub_add_cancel] at hprod
  exact ((cyclotomic.irreducible (by omega : 0 < d)).prime.dvd_or_dvd hprod).resolve_left hA

/-- Each j in J denotes the prime-power level p^(j+1). -/
theorem witness_mass_dvd {N D p : ℕ} [hp : Fact p.Prime] {A B W : ℤ[X]}
    (J : Finset ℕ) (hA : CyclicMask N D A W) (hB : CyclicMask N D B W)
    (hlevels : ∀ j ∈ J, p^(j+1) ∣ N)
    (hmiss : ∀ j ∈ J, ¬cyclotomic (p^(j+1)) ℤ ∣ A ∨ ¬cyclotomic (p^(j+1)) ℤ ∣ B) :
    (p : ℤ)^J.card ∣ W.eval 1 := by
  have hprod : (∏ j ∈ J, cyclotomic (p^(j+1)) ℤ) ∣ W := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      have hpi := cyclotomic.irreducible (pow_pos hp.out.pos (i+1))
      have hpj := cyclotomic.irreducible (pow_pos hp.out.pos (j+1))
      apply hpi.isRelPrime_iff_not_dvd.mpr
      intro hdiv
      have heq := cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic _ ℤ)
        (cyclotomic.monic _ ℤ) (hpi.associated_of_dvd hpj hdiv))
      have := pow_right_injective₀ hp.out.pos hp.out.ne_one heq
      omega
    · intro j hj
      have hd : 1 < p^(j+1) := one_lt_pow₀ hp.out.one_lt (by omega)
      rcases hmiss j hj with h | h
      · exact forced_factor hd (hlevels j hj) hA h
      · exact forced_factor hd (hlevels j hj) hB h
  simpa [Polynomial.eval_prod] using (Polynomial.eval_dvd (x := (1 : ℤ)) hprod)

theorem cyclic_mass {N D : ℕ} {A W : ℤ[X]} (hrow : CyclicMask N D A W) :
    A.eval 1 * W.eval 1 = (D : ℤ) * N := by
  unfold CyclicMask at hrow
  have h := Polynomial.eval_dvd (x := (1 : ℤ)) hrow
  simpa [sub_eq_zero] using h

/-- The arithmetic obstruction directly from the two cleared polynomial identities.
The bound is strongest when J contains every non-common level. -/
theorem denominator_bound {N D k p : ℕ} [hp : Fact p.Prime] {A B W : ℤ[X]}
    (hN : N ≠ 0) (hD : D ≠ 0) (hk : k ≠ 0) (hsize : A.eval 1 = k)
    (J : Finset ℕ) (hA : CyclicMask N D A W) (hB : CyclicMask N D B W)
    (hlevels : ∀ j ∈ J, p^(j+1) ∣ N)
    (hmiss : ∀ j ∈ J, ¬cyclotomic (p^(j+1)) ℤ ∣ A ∨ ¬cyclotomic (p^(j+1)) ℤ ∣ B) :
    padicValNat p k + J.card ≤ padicValNat p D + padicValNat p N := by
  have heq := cyclic_mass hA
  rw [hsize] at heq
  have hmass := congrArg Int.natAbs heq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hmass
  have hn : (W.eval 1).natAbs ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hmass
    exact (Nat.mul_ne_zero hD hN) hmass.symm
  have hdvd := witness_mass_dvd J hA hB hlevels hmiss
  have hnat := Int.natAbs_dvd_natAbs.mpr hdvd
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hnat
  have hle := (padicValNat_dvd_iff_le (p := p) hn).mp hnat
  have he := congrArg (padicValNat p) hmass
  rw [padicValNat.mul hk hn, padicValNat.mul hD hN] at he
  omega

noncomputable def weightMask {N : ℕ} [NeZero N] (w : ZMod N → ℤ) : ℤ[X] :=
  ∑ y, C (w y) * X ^ y.val

private theorem residue_sum {N : ℕ} [NeZero N] {R : Type*} [AddCommMonoid R]
    (h : ℕ → R) : (∑ x : ZMod N, h x.val) = ∑ j ∈ range N, h j := by
  apply Finset.sum_bij (fun x _ => x.val)
  · intro x _
    exact mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ hxy
    exact ZMod.val_injective N hxy
  · intro j hj
    refine ⟨(j : ZMod N), mem_univ _, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
  · intro x _
    rfl

end Weak42Hour2

namespace Weak42Hour2

/-- Every prime dividing the mass of an exact cyclic tile occurs at a positive
prime-power level of its mask. The level divides the same period. -/
theorem exact_mask_has_prime_power {N k p : ℕ} [Fact p.Prime] {A W : ℤ[X]}
    (hN : N ≠ 0) (hk : k ≠ 0) (hsize : A.eval 1 = k) (hpk : p ∣ k)
    (hrow : CyclicMask N 1 A W) :
    ∃ j < padicValNat p N, cyclotomic (p^(j+1)) ℤ ∣ A := by
  by_contra! h
  have hl := denominator_bound (p := p) hN (by decide : 1 ≠ 0) hk hsize
    (range (padicValNat p N)) hrow hrow (by
      intro j hj
      exact (padicValNat_dvd_iff_le hN).mpr (mem_range.mp hj)) (by
      intro j hj
      exact Or.inl (h j (mem_range.mp hj)))
  have hv : 1 ≤ padicValNat p k :=
    (padicValNat_dvd_iff_le hk).mp (by simpa using hpk : p^1 ∣ k)
  rw [card_range, padicValNat_one_right, zero_add] at hl
  omega

theorem exact_nat_rows_have_prime_power {N p : ℕ} [NeZero N] [Fact p.Prime]
    (A : Finset ℕ) (hA : A.card ≠ 0) (hcard : p ∣ A.card)
    (w : ZMod N → ℤ) (rows : ∀ x, ∑ a ∈ A, w (x - (a : ZMod N)) = 1) :
    ∃ j < padicValNat p N, cyclotomic (p^(j+1)) ℤ ∣ ∑ a ∈ A, (X : ℤ[X])^a := by
  let f : ℤ[X] := X ^ N - 1
  let q := AdjoinRoot.mk f
  let z := q X
  have hz : z ^ N = 1 := by
    have h := AdjoinRoot.mk_self (f := f)
    change q (X ^ N - 1) = 0 at h
    simpa [map_sub, map_pow, map_one, sub_eq_zero, z] using h
  have hχ (a b : ZMod N) : z ^ (a+b).val = z ^ a.val * z ^ b.val := by
    rw [← pow_add]
    rcases lt_or_ge (a.val + b.val) N with h | h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_val_of_le h, pow_add, hz, mul_one]
  let c := q.comp C
  have χnat (a : ℕ) : z ^ (a : ZMod N).val = z ^ a := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod a hz]
  have he : (∑ a ∈ A, z^a) * (∑ y : ZMod N, c (w y) * z^y.val) =
      ∑ x : ZMod N, z^x.val := by
    calc
      _ = ∑ a ∈ A, ∑ y : ZMod N, c (w y) * z^(y+(a : ZMod N)).val := by
        simp only [sum_mul, mul_sum, hχ, χnat]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro y _
        ac_rfl
      _ = ∑ a ∈ A, ∑ x : ZMod N, c (w (x-(a : ZMod N))) * z^x.val := by
        apply sum_congr rfl
        intro a _
        simpa using Equiv.sum_comp (Equiv.addRight (a : ZMod N))
          (fun x : ZMod N => c (w (x-a)) * z^x.val)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_mul, ← map_sum, rows, map_one, one_mul]
  rw [residue_sum (fun j => z^j)] at he
  apply exact_mask_has_prime_power (NeZero.ne N) hA
    (by simp [eval_finsetSum]) hcard (W := weightMask w)
  apply (AdjoinRoot.mk_eq_mk (f := f)).mp
  simpa only [weightMask, Nat.cast_one, map_mul, map_one, one_mul, map_sum,
    map_pow, c, RingHom.comp_apply, z, q] using he

end Weak42Hour2

open Finset

namespace Weak42Hour5

/-- Every finite-range sequence on the integers with constant convolution
rows for a nonempty finite set is itself periodic. The same sequence is
preserved, so its value at the origin is preserved as well. -/
theorem finite_range_convolution_periodic {M : Type*} [AddCommGroup M]
    (A : Finset ℤ) (hA : A.Nonempty) (w : ℤ → M) (hw : (Set.range w).Finite)
    (D : M) (hrows : ∀ j : ℤ, (∑ a ∈ A, w (j - a)) = D) :
    ∃ P : ℕ, 0 < P ∧ ∀ j : ℤ, w (j + (P : ℤ)) = w j := by
  classical
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : lo ∈ A := A.min'_mem hA
  have hhi : hi ∈ A := A.max'_mem hA
  have hbounds (a : ℤ) (ha : a ∈ A) : lo ≤ a ∧ a ≤ hi :=
    ⟨A.min'_le a ha, A.le_max' a ha⟩
  have hspan := (hbounds lo hlo).2
  let d := (hi - lo + 1).toNat
  have hd : (d : ℤ) = hi - lo + 1 := by dsimp [d]; omega
  letI : Finite (Set.range w) := hw.to_subtype
  let block (u : ℤ) (s : Fin d) : Set.range w := ⟨w (u + (s.val : ℤ)), _, rfl⟩
  obtain ⟨i, j, hne, hblocks⟩ := Finite.exists_ne_map_eq_of_infinite block
  obtain ⟨u, v, huv, heq⟩ : ∃ u v : ℤ, u < v ∧ block u = block v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hblocks⟩
    · exact ⟨j, i, h, hblocks.symm⟩
  let P := (v - u).toNat
  have hP : (P : ℤ) = v - u := by dsimp [P]; omega
  refine ⟨P, by omega, ?_⟩
  let delta (x : ℤ) := w (x + (P : ℤ)) - w x
  have hzero (z : ℤ) : (∑ a ∈ A, delta (z - a)) = 0 := by
    calc
      _ = (∑ a ∈ A, w ((z + (P : ℤ)) - a)) - ∑ a ∈ A, w (z - a) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro a _
        exact congrArg (fun y => w y - w (z - a)) (by omega : z - a + (P : ℤ) = z + P - a)
      _ = 0 := by rw [hrows, hrows, sub_self]
  have hforce (z b : ℤ) (hb : b ∈ A)
      (hother : ∀ a ∈ A, a ≠ b → delta (z-a) = 0) : delta (z-b) = 0 := by
    have hsingle : (∑ a ∈ A, delta (z-a)) = delta (z-b) :=
      sum_eq_single b hother (fun h => False.elim (h hb))
    exact hsingle.symm.trans (hzero z)
  let Q (y : ℤ) := ∀ x : ℤ, y ≤ x → x < y + (d : ℤ) → delta x = 0
  have hstart : Q u := by
    intro x hbot htop
    let s : Fin d := ⟨(x - u).toNat, by omega⟩
    have hs : (s.val : ℤ) = x - u := by dsimp [s]; omega
    have h := congrArg Subtype.val (congrFun heq s)
    change w (u + (s.val : ℤ)) = w (v + (s.val : ℤ)) at h
    rw [hs, show u + (x-u) = x by omega, show v + (x-u) = x + (P : ℤ) by omega] at h
    exact sub_eq_zero.mpr h.symm
  have hforward (y : ℤ) (h : Q y) : Q (y+1) := by
    intro x hbot htop
    by_cases hlt : x < y + (d : ℤ)
    · exact h x (by omega) hlt
    · have hnew := hforce (x+lo) lo hlo (by
        intro a ha hne
        have := hbounds a ha
        exact h _ (by omega) (by omega))
      simpa only [add_sub_cancel_right] using hnew
  have hbackward (y : ℤ) (h : Q y) : Q (y-1) := by
    intro x hbot htop
    by_cases hle : y ≤ x
    · exact h x hle (by omega)
    · have hnew := hforce (x+hi) hi hhi (by
        intro a ha hne
        have := hbounds a ha
        exact h _ (by omega) (by omega))
      simpa only [add_sub_cancel_right] using hnew
  have hall (y : ℤ) : Q y := Int.inductionOn' (motive := Q) y u hstart
    (fun z _ => hforward z) (fun z _ => hbackward z)
  intro j
  exact sub_eq_zero.mp (hall j j le_rfl (by omega))


end Weak42Hour5
namespace Weak42Hour2

/-- Every exact translation cover of the integers by a nonempty finite natural
mask forces a prime-power factor for every prime dividing its cardinality. -/
theorem integer_cover_has_prime_power {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (hA : A.Nonempty) (hp : p ∣ A.card) (T : Set ℤ)
    (hcover : ∀ j : ℤ, ∃! a : ℕ, a ∈ A ∧ j - (a : ℤ) ∈ T) :
    ∃ j : ℕ, cyclotomic (p^(j+1)) ℤ ∣ ∑ a ∈ A, (X : ℤ[X])^a := by
  classical
  let w (i : ℤ) : ℤ := if i ∈ T then 1 else 0
  have wr (j : ℤ) : ∑ a ∈ A, w (j - (a : ℤ)) = 1 := by
    obtain ⟨a, ⟨ha, hat⟩, hu⟩ := hcover j
    rw [sum_eq_single a]
    · simp [w, hat]
    · intro b hb hba
      have hbt : j - (b : ℤ) ∉ T := fun h => hba (hu b ⟨hb,h⟩)
      simp [w, hbt]
    · exact fun h => (h ha).elim
  have fin : (Set.range w).Finite := by
    apply (Set.finite_Icc (0 : ℤ) 1).subset
    rintro _ ⟨i,rfl⟩
    by_cases h : i ∈ T <;> simp [w,h]
  let e : ℕ ↪ ℤ := ⟨(↑), Nat.cast_injective⟩
  have wr' (j : ℤ) : ∑ b ∈ A.map e, w (j-b) = 1 := by
    simpa [e] using wr j
  obtain ⟨N,hN,period⟩ := Weak42Hour5.finite_range_convolution_periodic
    (A.map e) hA.map w fin 1 wr'
  letI : NeZero N := ⟨hN.ne'⟩
  let W (x : ZMod N) := w x.val
  have per : Function.Periodic w (N : ℤ) := period
  have hW (j : ℤ) : W (j : ZMod N) = w j := by
    change w ((j : ZMod N).val : ℤ) = w j
    rw [ZMod.val_intCast]
    have h := per.int_mul (j / N) (j % N)
    change w (j % (N : ℤ) + (j / (N : ℤ)) * (N : ℤ)) = w (j % (N : ℤ)) at h
    rw [mul_comm (j / (N : ℤ)), Int.emod_add_mul_ediv] at h
    exact h.symm
  have rows (x : ZMod N) : ∑ a ∈ A, W (x-(a : ZMod N)) = 1 := by
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
    convert wr j using 1
    apply sum_congr rfl
    intro a _
    simpa using hW (j - (a : ℤ))
  obtain ⟨j,_,hj⟩ := exact_nat_rows_have_prime_power A hA.card_pos.ne' hp W rows
  exact ⟨j,hj⟩

end Weak42Hour2

open Polynomial Finset
open scoped Polynomial

namespace Weak42Hour10.Structure

/-- Literal ordinary representatives of the interleaved two masks. -/
def sites : List ℕ :=
  [0,1,40,90,109,130,157,200,205,253,290,301,360,400,409,450,457,490,505,553,
   560,601,650,709,720,757,760,805,810,850,853,901,920,1009,1010,1057,1080,
   1105,1120,1153,1170,1201,1210,1280,1309,1357,1370,1405,1440,1453,1480,
   1501,1530,1570,1609,1640,1657,1705,1730,1753]

noncomputable def poly (L : List ℕ) : ℤ[X] := (L.map fun e => (X : ℤ[X]) ^ e).sum

def weight (L : List ℕ) (x : ℤ) := (L.map fun e => x ^ e).sum

theorem poly_eval (L : List ℕ) (x : ℤ) : (poly L).eval x = weight L x := by
  induction L with
  | nil => simp [poly, weight]
  | cons a t ht =>
    simpa [poly,weight] using congrArg (fun z : ℤ => x ^ a + z) ht

def geomThree (j : ℕ) : ℤ := 1 + 2 ^ (3 ^ j) + (2 ^ (3 ^ j)) ^ 2

theorem geom_eval (j : ℕ) :
    (cyclotomic (3 ^ (j+1)) ℤ).eval 2 = geomThree j := by
  rw [cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  simp [geomThree, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem no_ternary_factor (j : ℕ) : ¬cyclotomic (3^(j+1)) ℤ ∣ poly sites := by
  intro h
  have hd := Polynomial.eval_dvd (x := (2 : ℤ)) h
  rw [poly_eval, geom_eval] at hd
  by_cases hj : j ≤ 6
  · interval_cases j <;> (exfalso; exact (by decide : ¬ _ ) hd)
  · have h7 : 7 ≤ j := by omega
    have hg : 3^7 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide) h7
    have hbound : (2:ℤ)^(3^7 : ℕ) ≤ 2^(3^j) := pow_le_pow_right₀ (by decide) hg
    have hpositive : 0 < weight sites 2 := by decide
    have hsmall : weight sites 2 < (2:ℤ)^(3^7 : ℕ) := by decide
    have hlarge : weight sites 2 < geomThree j := by
      unfold geomThree
      have hs : 0 ≤ ((2:ℤ)^(3^j))^2 := sq_nonneg _
      omega
    exact (not_lt_of_ge (Int.le_of_dvd hpositive hd)) hlarge


def mask : Finset ℕ := sites.toFinset

theorem mask_card : mask.card = 60 := by decide

theorem poly_toFinset (L : List ℕ) (h : L.Nodup) :
    poly L = ∑ a ∈ L.toFinset, (X : ℤ[X]) ^ a := by
  induction L with
  | nil => simp [poly]
  | cons a t ih =>
    have hn := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hn.1), ← ih hn.2]
    simp [poly]

theorem no_ternary_factor_finset :
    ¬ ∃ j : ℕ, cyclotomic (3^(j+1)) ℤ ∣ ∑ a ∈ mask, (X : ℤ[X]) ^ a := by
  rintro ⟨j,h⟩
  apply no_ternary_factor j
  rw [poly_toFinset sites (by decide)]
  exact h

end Weak42Hour10.Structure
namespace Weak42Hour10.Structure

theorem no_integer_tiler (T : Set ℤ) :
    ¬ ∀ j : ℤ, ∃! t : ℤ, t ∈ T ∧ j-t ∈ mask.image Int.ofNat := by
  intro cover
  apply no_ternary_factor_finset
  apply Weak42Hour2.integer_cover_has_prime_power mask (p := 3)
    (card_pos.mp (by rw [mask_card]; decide)) (by rw [mask_card]; decide) T
  intro j
  obtain ⟨t, ⟨ht,hat⟩, hu⟩ := cover j
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hat
  have he' : (a : ℤ) = j - t := he
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · rwa [he', _root_.sub_sub_cancel]
  · rintro b ⟨hb,hbt⟩
    have hmem : j - (j - (b : ℤ)) ∈ mask.image Int.ofNat := by
      rw [_root_.sub_sub_cancel]
      exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have h := hu (j - b) ⟨hbt,hmem⟩
    omega


theorem no_nat_rows (u : ℤ → ℕ) :
    ¬ ∀ n : ℤ, ∑ a ∈ mask.image Int.ofNat, u (n-a) = 1 := by
  intro rows
  let S := mask.image Int.ofNat
  apply no_integer_tiler {x | 0 < u x}
  intro n
  have hr : ∑ a ∈ S, u (n-a) = 1 := rows n
  have hex : ∃ a ∈ S, 0 < u (n-a) := by
    by_contra h
    have hzero : (∑ a ∈ S, u (n-a)) = 0 := by
      apply sum_eq_zero
      intro a ha
      exact Nat.eq_zero_of_not_pos (fun hpos => h ⟨a, ha, hpos⟩)
    omega
  obtain ⟨a,ha,hpos⟩ := hex
  refine ⟨n-a, ⟨hpos, by simpa [S] using ha⟩, ?_⟩
  rintro t ⟨ht,hat⟩
  change 0 < u t at ht
  by_contra hne
  have hmem : n-t ∈ S.erase a := mem_erase.mpr ⟨by omega, hat⟩
  have hle := single_le_sum (f := fun b : ℤ => u (n-b))
    (fun _ _ => Nat.zero_le _) hmem
  have he := sum_erase_add (s := S) (fun b : ℤ => u (n-b)) ha
  rw [hr] at he
  rw [_root_.sub_sub_cancel] at hle
  omega

end Weak42Hour10.Structure

namespace Weak42Ten.Direct

open Finset

/-- Literal period-1800 mask, the even first CRT box and the odd second box. -/
def cells : List ℕ := [0,1,40,90,109,130,157,200,205,253,290,301,360,400,409,450,457,490,505,553,560,601,650,709,720,757,760,805,810,850,853,901,920,1009,1010,1057,1080,1105,1120,1153,1170,1201,1210,1280,1309,1357,1370,1405,1440,1453,1480,1501,1530,1570,1609,1640,1657,1705,1730,1753]

/-- Numerator on all natural representatives of the cyclic group. -/
def num (z : ℕ) : ℕ :=
  if z%2 = 1 then 0 else
    let d := Nat.gcd (z/2) 900
    if d = 1 then 10 else if d = 2 then 10 else if d = 3 then 8 else if d = 4 then 10 else if d = 9 then 8 else if d = 15 then 12 else if d = 30 then 45 else if d = 60 then 45 else if d = 75 then 12 else if d = 90 then 60 else if d = 900 then 240 else 0

def row (x : ℕ) : ℕ := (cells.map fun a => num ((x+1800-a)%1800)).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_rows : ((List.range 1800).all (fun x => row x == 240)) = true := by decide

theorem certificate (x : ℕ) (hx : x < 1800) : row x = 240 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp all_rows x (List.mem_range.mpr hx))

theorem anchor : num 0 = 240 := by decide

theorem distinct_cells : cells.Nodup := by decide

end Weak42Ten.Direct

namespace Weak42Ten.Transfer
open Finset

def intMask (l : List ℕ) : Finset ℤ := l.toFinset.image Int.ofNat
def intNum (num : ℕ → ℕ) (j : ℤ) := num ((j%1800).toNat)
noncomputable def intWeight (num : ℕ → ℕ) (j : ℤ) : ℝ := (intNum num j : ℝ)/240

theorem integer_numerators (l : List ℕ) (num : ℕ → ℕ) (nd : l.Nodup)
    (hb : ∀ a ∈ l, a < 1800)
    (hr : ∀ r < 1800, (l.map (fun a => num ((r+1800-a)%1800))).sum = 240) (x : ℤ) :
    (∑ a ∈ intMask l, intNum num (x-a)) = 240 := by
  let r := (x%1800).toNat
  have hr' : r < 1800 := by dsimp [r]; omega
  have hshift (a : ℕ) (ha : a ∈ l.toFinset) :
      intNum num (x-(a : ℤ)) = num ((r+1800-a)%1800) := by
    have hab := hb a (List.mem_toFinset.mp ha)
    unfold intNum
    congr 1
    dsimp [r]
    omega
  rw [intMask, sum_image (fun _ _ _ _ eq => Int.ofNat.inj eq)]
  calc
    _ = ∑ a ∈ l.toFinset, num ((r+1800-a)%1800) := sum_congr rfl fun a ha => hshift a ha
    _ = _ := (List.sum_toFinset _ nd).trans (hr r hr')

theorem integer_weak (l : List ℕ) (num : ℕ → ℕ)
    (ha : num 0 = 240)
    (hn : ∀ x : ℤ, (∑ a ∈ intMask l, intNum num (x-a)) = 240) :
    (∀ x, 0 ≤ intWeight num x) ∧ intWeight num 0 = 1 ∧
      ∀ x, (∑ a ∈ intMask l, intWeight num (x-a)) = 1 := by
  refine ⟨fun x => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_, ?_⟩
  · change (num 0 : ℝ) / 240 = 1
    norm_num [ha]
  · intro x
    have h : (∑ a ∈ intMask l, (intNum num (x-a) : ℝ)) = 240 := by exact_mod_cast hn x
    simp only [intWeight, div_eq_mul_inv, ← sum_mul, h]
    norm_num

end Weak42Ten.Transfer

namespace Weak42Ten.Direct

open Finset

abbrev integerMask : Finset ℤ := Weak42Ten.Transfer.intMask cells

abbrev numerator := Weak42Ten.Transfer.intNum num

noncomputable abbrev weight := Weak42Ten.Transfer.intWeight num

private theorem bounded (a : ℕ) (ha : a ∈ cells) : a < 1800 := by
  have h : cells.all (fun z => decide (z < 1800)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem integer_numerators (x : ℤ) : (∑ a ∈ integerMask, numerator (x-a)) = 240 :=
  Weak42Ten.Transfer.integer_numerators cells num distinct_cells bounded certificate x

/-- The literal integer mask has the nonnegative, anchored periodic
weight claimed in the finite certificate, with every integer row equal to one. -/
theorem integer_weak : (∀ x, 0 ≤ weight x) ∧ weight 0 = 1 ∧
    ∀ x, (∑ a ∈ integerMask, weight (x-a)) = 1 :=
  Weak42Ten.Transfer.integer_weak cells num anchor integer_numerators


end Weak42Ten.Direct

namespace Weak42Ten.RealGeometry
open Set

def twice (C : Finset ℤ) := C.image (fun a => 2*a)

theorem twice_injective : Function.Injective (fun a : ℤ => 2*a) := by
  intro a b h
  change 2*a = 2*b at h
  omega

theorem twice_weak {C : Finset ℤ} {w : ℤ → ℝ}
    (h : ∀ n, ∑ a ∈ C, w (n-a) = 1) (n : ℤ) :
    ∑ a ∈ twice C, w ((n-a)/2) = 1 := by
  rw [twice, Finset.sum_image (fun _ _ _ _ hab => twice_injective hab)]
  convert h (n/2) using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  omega

theorem recover_rows {C : Finset ℤ} {u : ℤ → ℕ}
    (h : ∀ n, ∑ a ∈ twice C, u (n-a) = 1) (n : ℤ) :
    ∑ a ∈ C, u (2*(n-a)) = 1 := by
  specialize h (2*n)
  rw [twice, Finset.sum_image (fun _ _ _ _ hab => twice_injective hab)] at h
  simpa only [mul_sub] using h

theorem twice_geometry (C : Finset ℤ) :
    ∃ (a b : Fin C.card → ℝ),
      (∀ i, a i < b i) ∧ (∀ i j, i < j → b i < a j) ∧
      (⋃ z ∈ twice C, Ioo (z:ℝ) ((z:ℝ)+1)) = ⋃ i, Ioo (a i) (b i) := by
  let e := C.orderEmbOfFin (k := C.card) rfl
  let a (i : Fin C.card) : ℝ := ((2 * e i : ℤ) : ℝ)
  refine ⟨a, fun i => a i + 1, fun _ => lt_add_one _, ?_, ?_⟩
  · intro i j hij
    have h : e i < e j := e.strictMono hij
    change ((2*e i:ℤ):ℝ)+1 < ((2*e j:ℤ):ℝ)
    exact_mod_cast (show 2*e i+1 < 2*e j by omega)
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z,hz,hx⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      have he : v ∈ Set.range e := by
        simpa [e,Finset.range_orderEmbOfFin] using hv
      obtain ⟨i,hi⟩ := he
      exact ⟨i,by simpa [a,hi] using hx⟩
    · rintro ⟨i,hi⟩
      exact ⟨2*e i, Finset.mem_image.mpr ⟨e i,C.orderEmbOfFin_mem rfl i,rfl⟩,hi⟩

end Weak42Ten.RealGeometry

/- Portions adapted from Kenta Kitamura's WeakTilingCounterexample.lean (5bf93234),
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0. -/

namespace Weak42Ten.RealWeak
open MeasureTheory Set ENNReal NNReal
open scoped Classical
noncomputable section

def omegaOf (cells : Finset ℤ) : Set ℝ :=
  ⋃ a ∈ cells, Set.Ioo (a : ℝ) ((a : ℝ)+1)

theorem measurableCells (cells : Finset ℤ) : MeasurableSet (omegaOf cells) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

def atomicMeasure (w : ℤ → ℝ≥0) : Measure ℝ :=
  Measure.sum fun n : ℤ => w n • Measure.dirac (n : ℝ)

def nuWeight (w : ℤ → ℝ≥0) (n : ℤ) : ℝ≥0 := if n = 0 then 0 else w n

theorem convolution_nu_weights (cells : Finset ℤ) (muWeight : ℤ → ℝ≥0)
    (muWeight_zero : muWeight 0 = 1) (convolution_weights : ∀ j, ∑ a ∈ cells, muWeight (j - a) = 1) (j : ℤ) :
    ∑ a ∈ cells, nuWeight muWeight (j - a) = if j ∈ cells then 0 else 1 := by
  by_cases hj : j ∈ cells
  · simp only [hj, if_true]
    have hconv := convolution_weights j
    rw [← Finset.sum_erase_add _ _ hj] at hconv
    have hzero : ∑ a ∈ cells.erase j, muWeight (j - a) = 0 := by
      have hterm : muWeight (j - j) = 1 := by simpa using muWeight_zero
      rw [hterm] at hconv
      have hc : (∑ a ∈ cells.erase j, muWeight (j - a)) + 1 = (0 : ℝ≥0) + 1 := by
        simpa using hconv
      exact add_right_cancel hc
    rw [← Finset.sum_erase_add _ _ hj]
    rw [show nuWeight muWeight (j - j) = 0 by simp [nuWeight]]
    simp only [add_zero]
    calc
      ∑ a ∈ cells.erase j, nuWeight muWeight (j - a) =
          ∑ a ∈ cells.erase j, muWeight (j - a) := by
            apply Finset.sum_congr rfl
            intro a ha
            have haj : a ≠ j := by simpa using (Finset.mem_erase.1 ha).1
            have hja : j ≠ a := Ne.symm haj
            simp [nuWeight, sub_eq_zero, hja]
      _ = 0 := hzero
  · simp only [hj, if_false]
    calc
      ∑ a ∈ cells, nuWeight muWeight (j - a) = ∑ a ∈ cells, muWeight (j - a) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hja : j ≠ a := fun h ↦ hj (h ▸ ha)
        simp [nuWeight, sub_eq_zero, hja]
      _ = 1 := convolution_weights j

theorem atomicMeasure_locallyFinite (w : ℤ → ℝ≥0) :
    IsLocallyFiniteMeasure (atomicMeasure w) := by
  constructor
  intro x
  obtain ⟨a : ℤ, ha⟩ := exists_int_lt (x - 1)
  obtain ⟨b : ℤ, hb⟩ := exists_int_gt (x + 1)
  refine ⟨Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds (by constructor <;> linarith), ?_⟩
  rw [atomicMeasure, Measure.sum_apply _ measurableSet_Ioo]
  rw [tsum_eq_sum (s := Finset.Icc a b)]
  · rw [ENNReal.sum_lt_top]
    intro n hn
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioo]
    by_cases hni : (n : ℝ) ∈ Ioo (x - 1) (x + 1)
    · rw [Set.indicator_of_mem hni]
      change (w n : ℝ≥0∞) * 1 < ⊤
      simp only [mul_one, ENNReal.coe_lt_top]
    · rw [Set.indicator_of_notMem hni, smul_zero]
      exact ENNReal.zero_lt_top
  · intro n hn
    have hn' : (n : ℝ) ∉ Ioo (x - 1) (x + 1) := by
      simp only [Finset.mem_Icc, not_and_or] at hn
      intro hmem
      rcases hn with hn | hn
      · exact hn (Int.cast_le.1 (le_of_lt (lt_trans ha hmem.1)))
      · exact hn (Int.cast_le.1 (le_of_lt (lt_trans hmem.2 hb)))
    simp [Measure.smul_apply, hn']



theorem integral_atomicMeasure (omega : Set ℝ) (omega_measurable : MeasurableSet omega) (w : ℤ → ℝ≥0) (x : ℝ) :
    ∫ t, omega.indicator (fun _ ↦ (1 : ℝ)) (x - t) ∂atomicMeasure w =
      ENNReal.toReal (∑' n : ℤ, (w n : ℝ≥0∞) *
        if x - (n : ℝ) ∈ omega then 1 else 0) := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    simp only [atomicMeasure, lintegral_sum_measure, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul, lintegral_dirac]
    apply tsum_congr
    intro n
    by_cases hn : x - (n : ℝ) ∈ omega <;> simp [hn]
  · exact Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : x - t ∈ omega <;> simp [Set.indicator, ht]
  · exact ((measurable_const.indicator omega_measurable).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable



theorem mem_cell_sub_iff (cells : Finset ℤ) {x : ℝ} {j n : ℤ}
    (hx : x ∈ Ioo (j : ℝ) (j+1 : ℤ)) :
    x-(n:ℝ) ∈ omegaOf cells ↔ j-n ∈ cells := by
  push_cast at hx
  have aux (a : ℤ) : x - (n : ℝ) ∈ Ioo (a:ℝ) ((a:ℝ)+1) ↔ j-n = a := by
    constructor
    · intro h
      have hf := Int.floor_eq_on_Ico a (x-(n:ℝ)) ⟨h.1.le, h.2⟩
      have hj := Int.floor_eq_on_Ico j x ⟨hx.1.le,hx.2⟩
      simpa only [Int.floor_sub_intCast,hj] using hf
    · intro h
      have hc : (j:ℝ)-(n:ℝ)=(a:ℝ) := by exact_mod_cast h
      constructor <;> linarith [hx.1,hx.2]
  simp only [omegaOf, mem_iUnion, exists_prop, aux]
  aesop

theorem integral_atomicMeasure_eq_sum (cells : Finset ℤ) (w : ℤ → ℝ≥0) {x : ℝ} {j : ℤ}
    (hx : x ∈ Ioo (j : ℝ) (j + 1 : ℤ)) :
    ∫ t, (omegaOf cells).indicator (fun _ ↦ (1 : ℝ)) (x - t) ∂atomicMeasure w =
      ((∑ a ∈ cells, w (j - a) : ℝ≥0) : ℝ) := by
  rw [integral_atomicMeasure _ (measurableCells cells)]
  simp_rw [mem_cell_sub_iff cells hx]
  have hsum :
      (∑' n : ℤ, (w n : ℝ≥0∞) * if j - n ∈ cells then 1 else 0) =
        ((∑ a ∈ cells, w (j - a) : ℝ≥0) : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := cells.image fun a ↦ j - a)]
    · rw [Finset.sum_image]
      · calc
          ∑ a ∈ cells, (w (j - a) : ℝ≥0∞) *
              (if j - (j - a) ∈ cells then 1 else 0) =
              ∑ a ∈ cells, (w (j - a) : ℝ≥0∞) := by
                apply Finset.sum_congr rfl
                intro a ha
                have hj : j - (j - a) = a := by omega
                simp [hj, ha]
          _ = ((∑ a ∈ cells, w (j - a) : ℝ≥0) : ℝ≥0∞) := by norm_cast
      · intro a ha b hb hab
        exact sub_right_inj.mp hab
    · intro n hn
      have hnot : j - n ∉ cells := by
        intro hmem
        apply hn
        refine Finset.mem_image.2 ⟨j - n, hmem, ?_⟩
        omega
      simp [hnot]
  rw [hsum]
  change ((↑(∑ a ∈ cells, w (j - a) : ℝ≥0) : ℝ≥0∞).toReal) = _
  rw [ENNReal.coe_toReal]



theorem exists_measure (cells : Finset ℤ) (w : ℤ → ℝ) (hn : ∀ n, 0 ≤ w n)
    (anchor : w 0 = 1) (rows : ∀ j, ∑ a ∈ cells, w (j-a) = 1) :
    ∃ ν : Measure ℝ, Bornology.IsBounded (omegaOf cells) ∧ MeasurableSet (omegaOf cells) ∧
      IsLocallyFiniteMeasure ν ∧ ∀ᵐ x ∂(volume : Measure ℝ),
        (∫ t, (omegaOf cells).indicator (fun _ => (1 : ℝ)) (x-t) ∂ν) =
          (omegaOf cells)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
  let m : ℤ → ℝ≥0 := fun n => ⟨w n, hn n⟩
  have hm0 : m 0 = 1 := NNReal.eq anchor
  have hm (j : ℤ) : ∑ a ∈ cells, m (j-a) = 1 := by
    apply Subtype.ext
    change (↑(∑ a ∈ cells, m (j-a)) : ℝ) = 1
    rw [NNReal.coe_sum]
    exact rows j
  refine ⟨atomicMeasure (nuWeight m), (Bornology.isBounded_biUnion_finset cells).mpr
    (fun a _ => Metric.isBounded_Ioo _ _), measurableCells cells, atomicMeasure_locallyFinite _, ?_⟩
  filter_upwards [(Set.countable_range (fun n : ℤ => (n:ℝ))).ae_notMem (volume : Measure ℝ)] with x hx
  let j := ⌊x⌋
  have hcell : x ∈ Ioo (j:ℝ) (j+1 : ℤ) := by
    push_cast
    exact ⟨Int.floor_lt_self_iff.mpr hx,Int.lt_floor_add_one x⟩
  rw [integral_atomicMeasure_eq_sum cells _ hcell, convolution_nu_weights cells m hm0 hm j]
  have homega : x ∈ omegaOf cells ↔ j ∈ cells := by
    simpa using mem_cell_sub_iff cells (n := 0) hcell
  by_cases hj : j ∈ cells <;> simp [hj,homega,Set.indicator]
end
end Weak42Ten.RealWeak

namespace Weak42Ten.WindowSampling

open MeasureTheory Set
open scoped ENNReal

/-- Each lattice point in A supplies one open unit interval. -/
def unitCells (A : Finset ℤ) : Set ℝ :=
  ⋃ a ∈ A, Ioo (a : ℝ) ((a : ℝ)+1)

private def window (x : ℝ) (a : ℤ) := Ioo (x-(a:ℝ)-1) (x-(a:ℝ))

private theorem unique_cell {a b : ℤ} {y : ℝ}
    (ha : y ∈ Ioo (a:ℝ) (a+1)) (hb : y ∈ Ioo (b:ℝ) (b+1)) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have le : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    exact (not_lt_of_ge le) (hb.1.trans ha.2)
  · have le : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    exact (not_lt_of_ge le) (ha.1.trans hb.2)

private theorem mem_window {x t : ℝ} {a : ℤ} :
    t ∈ window x a ↔ x-t ∈ Ioo (a:ℝ) (a+1) := by
  change _ ∧ _ ↔ _ ∧ _
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

private theorem indicator_sum (A : Finset ℤ) (x t : ℝ) :
    (unitCells A).indicator (fun _ => (1:ℝ)) (x-t) =
    ∑ a ∈ A, (window x a).indicator (fun _ => (1:ℝ)) t := by
  classical
  by_cases h : x-t ∈ unitCells A
  · rw [indicator_of_mem h]
    obtain ⟨a,ha,hm⟩ : ∃ a ∈ A, x-t ∈ Ioo (a:ℝ) (a+1) := by simpa only [unitCells,Set.mem_iUnion,exists_prop] using h
    rw [Finset.sum_eq_single a]
    · rw [indicator_of_mem (mem_window.mpr hm)]
    · intro b _ hba
      exact indicator_of_notMem (fun hb => hba (unique_cell (mem_window.mp hb) hm)) _
    · exact fun hn => (hn ha).elim
  · rw [indicator_of_notMem h]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    apply indicator_of_notMem
    intro ht
    exact h (by simpa only [unitCells,Set.mem_iUnion,exists_prop] using
      (show ∃ a ∈ A, x-t ∈ Ioo (a:ℝ) (a+1) from ⟨b,hb,mem_window.mp ht⟩))

private theorem integral_cell_sum (A : Finset ℤ) (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (x : ℝ) : (∫ t, (unitCells A).indicator (fun _ => (1:ℝ)) (x-t) ∂ν) =
    ∑ a ∈ A, ν.real (window x a) := by
  simp_rw [indicator_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    exact integral_indicator_one measurableSet_Ioo
  · intro a _
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    exact integrableOn_const measure_Ioo_lt_top.ne


private theorem mass_zero_or_ge_one (T : Set ℝ) (ν : Measure ℝ)
    (hν : ν = Measure.sum (fun t : T => Measure.dirac (t:ℝ)))
    (s : Set ℝ) (hs : MeasurableSet s) (hfin : ν s < ⊤) :
    ν.real s = 0 ∨ 1 ≤ ν.real s := by
  classical
  by_cases hit : ∃ t : T, (t:ℝ) ∈ s
  · obtain ⟨t,ht⟩ := hit
    have le : (1:ℝ≥0∞) ≤ ν s := by
      rw [hν,Measure.sum_apply _ hs]
      calc
        (1:ℝ≥0∞) = Measure.dirac (t:ℝ) s := (Measure.dirac_apply_of_mem ht).symm
        _ ≤ ∑' z : T, Measure.dirac (z:ℝ) s := ENNReal.le_tsum t
    right
    simpa [Measure.real_def] using (ENNReal.toReal_le_toReal (by simp) hfin.ne).mpr le
  · left
    have z : ν s = 0 := by
      rw [hν, Measure.sum_apply _ hs]
      exact ENNReal.tsum_eq_zero.mpr (fun t => by
        rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem (fun ht => hit ⟨t,ht⟩)])
    simp [Measure.real_def,z]

theorem rows_of_proper (A : Finset ℤ) (T : Set ℝ)
    (hloc : IsLocallyFiniteMeasure (Measure.sum (fun t : T => Measure.dirac (t:ℝ))))
    (hweak : ∀ᵐ x ∂(volume : Measure ℝ),
      (∫ t, (unitCells A).indicator (fun _ => (1:ℝ)) (x-t)
        ∂(Measure.sum (fun t : T => Measure.dirac (t:ℝ)))) =
         (unitCells A)ᶜ.indicator (fun _ => (1:ℝ)) x) :
    ∃ b : ℤ → ℕ, ∀ n : ℤ, ∑ a ∈ A, b (n-a) = 1 := by
  let ν := Measure.sum (fun t : T => Measure.dirac (t:ℝ))
  haveI : IsLocallyFiniteMeasure ν := hloc
  classical
  let P (x : ℝ) := (∑ a ∈ A, ν.real (window x a)) = (unitCells A)ᶜ.indicator (fun _ => (1:ℝ)) x
  have aeP : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [hweak] with x hx
    exact (integral_cell_sum A ν x).symm.trans hx
  have aeAll : ∀ᵐ u ∂(volume : Measure ℝ), ∀ j : ℤ, P ((j:ℝ)+u) := by
    apply ae_all_iff.mpr
    intro j
    exact (measurePreserving_add_left (volume : Measure ℝ) (j:ℝ)).quasiMeasurePreserving.ae aeP
  obtain ⟨u,hu,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioo (0:ℝ) 1) (by simp [Real.volume_Ioo]) (ae_restrict_of_ae aeAll)
  let v (k : ℤ) := ν.real (window ((k:ℝ)+u) 0) + if k=0 then (1:ℝ) else 0
  have nonneg (k : ℤ) : 0 ≤ v k := by dsimp [v]; split <;> positivity
  have mem_at (j : ℤ) : (j:ℝ)+u ∈ unitCells A ↔ j ∈ A := by
    have hj : (j:ℝ)+u ∈ Ioo (j:ℝ) (j+1) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    constructor
    · intro hx
      obtain ⟨a,ha,hm⟩ : ∃ a ∈ A, (j:ℝ)+u ∈ Ioo (a:ℝ) (a+1) := by simpa only [unitCells,Set.mem_iUnion,exists_prop] using hx
      exact unique_cell hm hj ▸ ha
    · intro hjA
      simpa only [unitCells,Set.mem_iUnion,exists_prop] using (show ∃ a ∈ A, (j:ℝ)+u ∈ Ioo (a:ℝ) (a+1) from ⟨j,hjA,hj⟩)
  have row (j : ℤ) : ∑ a ∈ A, v (j-a) = 1 := by
    have win (a : ℤ) : window (((j-a:ℤ):ℝ)+u) 0 = window ((j:ℝ)+u) a := by
      unfold window
      push_cast
      congr 1 <;> ring
    simp only [v,Finset.sum_add_distrib,win,sub_eq_zero]
    have eq := good j
    change (∑ a ∈ A, ν.real (window ((j:ℝ)+u) a)) = _ at eq
    rw [eq]
    by_cases hj : j ∈ A
    · simp [Set.indicator_of_notMem (show (j:ℝ)+u ∉ (unitCells A)ᶜ from fun h => h ((mem_at j).mpr hj)),
        Finset.sum_ite_eq, hj]
    · simp [Set.indicator_of_mem (show (j:ℝ)+u ∈ (unitCells A)ᶜ from fun h => hj ((mem_at j).mp h)),
        Finset.sum_ite_eq, hj]

  have hA : A.Nonempty := by
    by_contra e
    have hh := row 0
    simp [Finset.not_nonempty_iff_eq_empty.mp e] at hh
  have bound (k : ℤ) : v k ≤ 1 := by
    obtain ⟨a,ha⟩ := hA
    have le := Finset.single_le_sum (f := fun z : ℤ => v ((k+a)-z)) (fun z _ => nonneg _) ha
    simpa only [add_sub_cancel_right,row] using le
  have bits (k : ℤ) : v k = 0 ∨ v k = 1 := by
    by_cases hk : k=0
    · right
      exact le_antisymm (bound k) (by simp [v,hk])
    · have hmass := mass_zero_or_ge_one T ν rfl (window ((k:ℝ)+u) 0)
          measurableSet_Ioo (by exact measure_Ioo_lt_top)
      rcases hmass with hz|ho
      · exact Or.inl (by simp [v,hk,hz])
      · exact Or.inr (le_antisymm (bound k) (by simpa [v,hk] using ho))
  let b (k : ℤ) : ℕ := if v k = 0 then 0 else 1
  have hb (k : ℤ) : (b k:ℝ) = v k := by
    rcases bits k with h|h <;> simp [b,h]
  refine ⟨b,fun n => ?_⟩
  have hr : (∑ a ∈ A, (b (n-a):ℝ)) = 1 := by simpa only [hb] using row n
  exact_mod_cast hr

end Weak42Ten.WindowSampling

theorem OMA.disproof : ¬ (type_of% @WeakTiling.problem_4_2) := by
  intro positive
  let C := Weak42Ten.Direct.integerMask
  let D := Weak42Ten.RealGeometry.twice C
  have size : 3 ≤ C.card := by
    change 3 ≤ (Weak42Hour10.Structure.mask.image Int.ofNat).card
    rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h),
      Weak42Hour10.Structure.mask_card]
    decide
  let w := Weak42Ten.Direct.weight
  obtain ⟨hn, ha, hr⟩ := Weak42Ten.Direct.integer_weak
  have h0 : w (0 / 2) = 1 := by simpa [w] using ha
  obtain ⟨ν,hν⟩ := Weak42Ten.RealWeak.exists_measure D (fun n => w (n/2))
    (fun n => hn (n/2)) h0 (Weak42Ten.RealGeometry.twice_weak hr)
  let Ω := Weak42Ten.RealWeak.omegaOf D
  obtain ⟨T,hT⟩ := positive C.card size Ω (Weak42Ten.RealGeometry.twice_geometry C) ν hν
  obtain ⟨u,hu⟩ := Weak42Ten.WindowSampling.rows_of_proper D T hT.2.2.1 hT.2.2.2
  exact Weak42Hour10.Structure.no_nat_rows (fun j => u (2*j))
    (Weak42Ten.RealGeometry.recover_rows hu)
