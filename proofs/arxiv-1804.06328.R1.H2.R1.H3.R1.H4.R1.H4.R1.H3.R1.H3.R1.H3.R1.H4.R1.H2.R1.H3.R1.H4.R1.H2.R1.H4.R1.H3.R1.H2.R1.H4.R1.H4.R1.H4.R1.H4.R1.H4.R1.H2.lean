import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A pair of crossing estimates

The unit orbit of a difference y has size at least phi(N)/gcd(N,y).
Use the smallest gcd in each of two directions and apply iterated
Fourier divisibility. The two classes of pairs are disjoint and lie
across a common bipartition. The bound holds without a limit on the
other two exponents when the stated arithmetic implication holds.
Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

/-!
# Iterated prime-power Fourier gain

Generalizes `d6d80914/round6/Gain.lean` (Codex d6d80914) from `s = 1` to any `0 < s ≤ e`
for `N = m * q^e` (`q` prime, `¬ q ∣ m`): if `ν_S(y) = 0` for all `y` coprime to `m` with
`¬ q^s ∣ y.val`, then for any `y` coprime to `m` the `χ_y`-weighted indicator of `T`
projected to `ZMod (q^e)` has Fourier support exclusively on multiples of `q^s`.
Hence it is constant on fibers of `ZMod (q^e) → ZMod (q^(e-s))` of length `q^s`, making
`∑_{u ∈ T} χ_N(y, u)` equal to `q^s` times an algebraic integer, so
`S.card * (q^s)^2 ∣ T.card^2 * ν_S(y)`.
-/

namespace IteratedGain

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ) * x = (a : ℂ)) : b ∣ a := by
  let q : ℚ := (a : ℚ) / b
  have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm, h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b : ℚ) * (z : ℚ) = (a : ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast e.symm⟩

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N = m * n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y = b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y = i)).card =
      (univ.filter (fun y => f y = b)).card := by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective d (b - i)
    change f x = b - i at hx
    refine card_bij' (fun y _ => y + x) (fun y _ => y - x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intro y h
      simp [hx, (mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ, ZMod.card, sum_const, card_univ, ZMod.card, smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M = m * p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x = ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x) = chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y - x).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast a, ZMod.natCast_zmod_val, map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y - x) * j = 0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y - x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y - x) = 1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero, z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y + (y - x) by abel]
  rw [chi_add_right, u, mul_one]

omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
    (M : ℂ) * (∑ u ∈ S with f u = x, chi N y u) =
      ∑ j : ZMod M, (∑ u ∈ S, chi N y u * chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul, mul_assoc, ← chi_add_right]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_eq, ← sub_eq_add_neg, sub_eq_zero]
  rw [sum_filter, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp [mul_comm]

private lemma coprime_mod_of_dvd {a b n : ℕ} (hbn : b ∣ n) :
    b.Coprime (a % n) ↔ b.Coprime a := by
  obtain ⟨k, rfl⟩ := hbn
  have hdiv : a % (b * k) + k * (a / (b * k)) * b = a := by
    have h := Nat.mod_add_div a (b * k)
    linarith
  conv_rhs => rw [← hdiv]
  exact (Nat.coprime_add_mul_right_right b (a % (b * k)) (k * (a / (b * k)))).symm

private lemma dvd_mod_iff_of_dvd {a b n : ℕ} (hbn : b ∣ n) :
    b ∣ a % n ↔ b ∣ a := by
  have hdiv : a % n + n * (a / n) = a := Nat.mod_add_div a n
  have hdn : b ∣ n * (a / n) := dvd_mul_of_dvd_left hbn _
  constructor
  · intro h; rw [← hdiv]; exact dvd_add h hdn
  · intro h; rw [← hdiv] at h; exact (Nat.dvd_add_left hdn).mp h

private lemma shift_props {m q e s : ℕ} (he : N = m * q ^ e) (hq : q.Prime)
    (co : ¬ q ∣ m) (hs : s ≤ e) (y : ZMod N) (hy : m.Coprime y.val)
    (dv : q ^ s ∣ y.val) (i : ℕ) (hi : ¬ q ^ s ∣ i) :
    let w : ZMod N := y + ((m * i : ℕ) : ZMod N)
    m.Coprime w.val ∧ ¬ q ^ s ∣ w.val := by
  intro w
  have hw_val : w.val = (y.val + m * i) % N := by
    have hcast : w = ((y.val + m * i : ℕ) : ZMod N) := by
      dsimp [w]
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  have hmN : m ∣ N := ⟨q ^ e, he⟩
  have hqsN : q ^ s ∣ N := dvd_mul_of_dvd_right (Nat.pow_dvd_pow q hs) m |> fun h => he.symm ▸ h
  rw [hw_val, coprime_mod_of_dvd hmN, dvd_mod_iff_of_dvd hqsN]
  refine ⟨?_, ?_⟩
  · simpa [Nat.coprime_add_mul_right_right] using hy
  · intro hdiv
    have hmi : q ^ s ∣ m * i := (Nat.dvd_add_right dv).mp hdiv
    have hcop : (q ^ s).Coprime m := (hq.coprime_iff_not_dvd.mpr co).pow_left s
    exact hi (hcop.dvd_of_dvd_mul_left hmi)

private lemma vanish (hd : IsFormallyDual S T) {m q e s : ℕ} (hq : q.Prime) (co : ¬ q ∣ m)
    (hs : s ≤ e)
    (un : ∀ y : ZMod N, m.Coprime y.val → ¬ q ^ s ∣ y.val → nu S y = 0)
    (d : M ∣ N) (he : N = m * M) (eM : M = q ^ e) (y : ZMod N) (hy : m.Coprime y.val)
    (dv : q ^ s ∣ y.val) (j : ZMod M) (hj : ¬ q ^ s ∣ j.val) :
    ∑ u ∈ T, chi N y u * chi M j (ZMod.castHom d (ZMod M) u) = 0 := by
  let z := ((N / M * j.val : ℕ) : ZMod N)
  have hNM : N / M = m := by rw [he, Nat.mul_div_cancel _ (NeZero.pos M)]
  have hNmq : N = m * q ^ e := he.trans (congrArg (m * ·) eM)
  have ⟨hcop, hndvd⟩ := shift_props hNmq hq co hs y hy dv j.val hj
  have hz_eq : y + z = y + ((m * j.val : ℕ) : ZMod N) := by dsimp [z]; rw [hNM]
  have h := (isFormallyDual_symm hd).2.2 (y + z)
  rw [hz_eq, un _ hcop hndvd, Nat.cast_zero, mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  rw [← hz_eq] at zf
  refine (sum_congr rfl ?_).trans zf
  intro u _
  rw [chi_add_left, ← wave d j u]

private lemma factor {m q e s : ℕ} (hq : q.Prime) (co : ¬ q ∣ m) (hs : s ≤ e)
    (he : N = m * q ^ e) (hd : IsFormallyDual S T)
    (un : ∀ y : ZMod N, m.Coprime y.val → ¬ q ^ s ∣ y.val → nu S y = 0)
    (y : ZMod N) (hy : m.Coprime y.val) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (∑ u ∈ T, chi N y u) = ((q ^ s : ℕ) : ℂ) * c := by
  by_cases dv : q ^ s ∣ y.val
  case neg =>
    have h := (isFormallyDual_symm hd).2.2 y
    rw [un y hy dv, Nat.cast_zero, mul_zero] at h
    have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
    exact ⟨0, isIntegral_zero, by rw [mul_zero]; exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)⟩
  let M := q ^ e
  let L := q ^ (e - s)
  have : NeZero M := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero L := ⟨pow_ne_zero _ hq.ne_zero⟩
  have d : M ∣ N := ⟨m, he.trans (mul_comm ..)⟩
  have l : M = L * q ^ s := by
    dsimp [M, L]
    rw [← pow_add, Nat.sub_add_cancel hs]
  have g : L ∣ M := ⟨q ^ s, l⟩
  let f := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom g (ZMod L)
  let B (i : ZMod M) := ∑ u ∈ T with f u = i, chi N y u
  let repr (i : ZMod L) := (i.val : ZMod M)
  have eq (x : ZMod M) (i : ZMod L) (h : a x = i) : B x = B (repr i) := by
    have A : a x = a (repr i) := by simp only [repr, map_natCast, ZMod.natCast_zmod_val, h]
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M : ℂ) ≠ 0)
    unfold B
    rw [inv, inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q ^ s ∣ j.val
    · rw [flat g l A j hj]
    · have h0 : ∑ u ∈ T, chi N y u * chi M j (f u) = 0 :=
        vanish hd hq co hs un d he rfl y hy dv j hj
      rw [h0, zero_mul, zero_mul]
  refine ⟨∑ i, B (repr i), ?_, ?_⟩
  · apply IsIntegral.sum
    intro i _
    apply IsIntegral.sum
    intro u _
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
    exact isIntegral_one
  rw [← sum_fiberwise T f, ← sum_fiberwise univ a, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have size := blocks g (q ^ s) l i
  conv => rhs; lhs; arg 1; rw [← size]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => eq x i (mem_filter.mp hx).2

theorem gain :
    ∀ (N q m e s : ℕ) [NeZero N], q.Prime → ¬ q ∣ m → 0 < e → 0 < s → s ≤ e → N = m * q ^ e →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, m.Coprime y.val → ¬ q ^ s ∣ y.val → nu S y = 0) →
    ∀ y : ZMod N, m.Coprime y.val → S.card * (q ^ s) ^ 2 ∣ T.card ^ 2 * nu S y := by
  intro N q m e s _ hq co _ _ hs he S T hd un y hy
  obtain ⟨c, hc, eq⟩ := factor hq co hs he hd un y hy
  let f : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  apply integer_test (Nat.mul_pos hd.1.card_pos (pow_pos (pow_pos hq.pos s) 2)) (c * starRingEnd ℂ c)
  · exact hc.mul (IsIntegral.map (A := ℤ) f hc)
  have heq := (isFormallyDual_symm hd).2.2 y
  rw [eq, norm_mul, Complex.norm_natCast, mul_pow, ← mul_assoc, Complex.sq_norm] at heq
  rw [Complex.mul_conj]
  exact_mod_cast heq

end IteratedGain

namespace Mixed
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

private lemma orbit_size (y : ZMod N) :
    N.totient ≤ (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * y.val.gcd N := by
  let g := y.val.gcd N
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f (u : (ZMod N)ˣ) := (↑u*y,(u:ZMod N).val*g/N)
  have h : (univ : Finset (ZMod N)ˣ).card ≤ (A ×ˢ range g).card := by
    apply card_le_card_of_injOn f
    · intro u _
      refine mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_range.mpr ?_⟩
      change (u:ZMod N).val*g/N < g
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos N),mul_comm g]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) gp
    · intro u _ v _ h
      have e : (u:ZMod N)*y=↑v*y := congrArg Prod.fst h
      have d : (u:ZMod N).val*g/N=(v:ZMod N).val*g/N := congrArg Prod.snd h
      have m : (u:ZMod N).val*g%N=(v:ZMod N).val*g%N := by
        have z : ((u:ZMod N).val:ZMod N)*(g:ZMod N)=(v:ZMod N).val*(g:ZMod N) := by
          simp only [ZMod.natCast_zmod_val,g,← ZMod.mul_inv_eq_gcd,← mul_assoc,e]
        rw [← Nat.cast_mul,← Nat.cast_mul] at z
        simpa only [ZMod.val_natCast] using congrArg ZMod.val z
      apply Units.ext
      apply ZMod.val_injective N
      apply Nat.eq_of_mul_eq_mul_right gp
      exact (Nat.mod_add_div _ _).symm.trans (by rw [m,d,Nat.mod_add_div])
  rwa [card_product,card_range,card_univ,ZMod.card_units_eq_totient] at h

private lemma orbit_bound (m : ℕ) (d : m∣N)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (y : ZMod N) (co : m.Coprime y.val) :
    (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * nu S y ≤ (U S m).card := by
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f := ZMod.castHom d (ZMod m)
  have unit : IsUnit (f y) := by
    rw [← ZMod.natCast_zmod_val y,map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr co.symm
  let X := (S ×ˢ S).filter fun z => z.1-z.2 ∈ A
  have sub : X ⊆ U S m := by
    intro z hz
    obtain ⟨p,h⟩ := mem_filter.mp hz
    obtain ⟨u,_,e⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨p,?_⟩
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val,← e,map_mul]
    exact (u.isUnit.map f).mul unit
  apply le_trans _ (card_le_card sub)
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=A) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2),← smul_eq_mul,← sum_const]
  apply le_of_eq
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  rw [← inv u y]
  unfold nu
  congr 1
  ext w
  simp only [X, mem_filter]
  grind

private lemma pressure {p q m e : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (co : ¬q∣m) (ep : 0<e) (eq : N=m*q^e)
    (hd : IsFormallyDual S T)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (zero : nu S 1=0)
    (trans : ∀ Y n : ℕ, 0<Y → ¬p∣Y → S.card*Y^2∣T.card^2*n → S.card*Y∣T.card*n)
    (pos : ∃ z : ZMod N, m.Coprime z.val ∧ 0<nu S z) :
    S.card*N.totient ≤ T.card*(U S m).card := by
  let A := univ.filter fun z : ZMod N => m.Coprime z.val ∧ 0<nu S z
  have ne : A.Nonempty := by
    obtain ⟨z,h⟩ := pos
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let g (z : ZMod N) := z.val.gcd N
  have coord (z : ZMod N) (hz : m.Coprime z.val) : ∃ i≤e, g z=q^i := by
    apply (Nat.dvd_prime_pow hq).mp
    have d : g z∣N := Nat.gcd_dvd_right _ _
    rw [eq] at d
    exact (hz.symm.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left d
  obtain ⟨y,hy,mini⟩ := exists_min_image A g ne
  obtain ⟨_,cy,py⟩ := mem_filter.mp hy
  obtain ⟨s,se,ey⟩ := coord y cy
  have sp : 0<s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ey
    have un : IsUnit y := by
      have hh := (ZMod.isUnit_iff_coprime y.val N).mpr ey
      rwa [ZMod.natCast_zmod_val] at hh
    obtain ⟨u,eu⟩ := un
    have hz := inv u 1
    rw [mul_one,eu,zero] at hz
    omega
  have no (z : ZMod N) (cz : m.Coprime z.val) (nz : ¬q^s∣z.val) : nu S z=0 := by
    by_contra! h
    have u := mini z (mem_filter.mpr ⟨mem_univ _,cz,Nat.pos_of_ne_zero h⟩)
    obtain ⟨i,_,ei⟩ := coord z cz
    apply nz
    apply dvd_trans _ (show g z∣z.val from Nat.gcd_dvd_left _ _)
    rcases le_total s i with si|si
    · rw [ei];exact pow_dvd_pow _ si
    · rw [← ey]
      have v : g z≤g y := by
        rw [ei,ey]
        exact Nat.pow_le_pow_right hq.pos si
      rw [le_antisymm u v]
  have noP : ¬p∣q^s := fun d => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))
  have gn := IteratedGain.gain N q m e s hq co ep sp se eq S T hd no y cy
  have low := Nat.le_of_dvd (Nat.mul_pos hd.2.1.card_pos py)
    (trans (q^s) (nu S y) (pow_pos hq.pos _) noP gn)
  let B := univ.image fun u : (ZMod N)ˣ => ↑u*y
  have d : m∣N := ⟨q^e,eq⟩
  have bound : N.totient ≤ B.card*q^s := by rw [← ey];exact orbit_size y
  calc
    S.card*N.totient ≤ S.card*(B.card*q^s) := Nat.mul_le_mul_left _ bound
    _ = B.card*(S.card*q^s) := mul_left_comm ..
    _ ≤ B.card*(T.card*nu S y) := Nat.mul_le_mul_left _ low
    _ = T.card*(B.card*nu S y) := mul_left_comm ..
    _ ≤ T.card*(U S m).card := Nat.mul_le_mul_left _ (orbit_bound m d inv y cy)

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]


private lemma unit_axis {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have link (z : ZMod N) : (z.val:ZMod p) = f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,link,link,link,
      map_sub,sub_eq_zero]

private lemma mix {p r : ℕ} (a b : ℕ) (hp : p.Prime) (hr : r.Prime) (dp : p∣N) (dr : r∣N)
    (ps : IsPrimitive S) (i : ZMod p) (j : ZMod r)
    (axis : ∀ x∈S, (x.val:ZMod p)=i ∨ (x.val:ZMod r)=j) :
    (∃ z : ZMod N, (p^(a+1)*r^(b+1)).Coprime z.val ∧ 0<nu S z) ∧
    ∀ z ∈ U S (p^(a+1)*r^(b+1)),
    (z.1∈S ∧ z.2∈S) ∧
    (((z.1.val:ZMod p)=i ∧ (z.2.val:ZMod p)≠i) ∨
     ((z.1.val:ZMod p)≠i ∧ (z.2.val:ZMod p)=i)) ∧
    (z.1.val:ZMod r)≠(z.2.val:ZMod r) := by
  have good (x y : ZMod N) : (x-y).val.Coprime (p^(a+1)*r^(b+1)) ↔
      (x.val:ZMod p)≠(y.val:ZMod p) ∧ (x.val:ZMod r)≠(y.val:ZMod r) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by omega : 0<a+1),
      Nat.coprime_pow_right_iff (by omega : 0<b+1),unit_axis hp dp,unit_axis hr dr]
  constructor
  · obtain ⟨x,hx,xp⟩ := outside hp dp ps i
    obtain ⟨y,hy,yr⟩ := outside hr dr ps j
    refine ⟨x-y,((good x y).mpr ?_).symm,card_pos.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩⟩
    grind
  intro z hz
  obtain ⟨⟨u,v⟩,w⟩ := (show (z.1∈S ∧ z.2∈S) ∧
    (z.1-z.2).val.Coprime (p^(a+1)*r^(b+1)) by simpa only [U,mem_filter,mem_product] using hz)
  have := (good _ _).mp w
  grind

private lemma total {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (eq : N=p^(a+1)*q^(b+1)*r^(c+1)) (ps : IsPrimitive S)
    (i : ZMod p) (j : ZMod q) (k : ZMod r)
    (cen : ∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) :
    (∃ z : ZMod N, (p^(a+1)*q^(b+1)).Coprime z.val ∧ 0<nu S z) ∧
    (∃ z : ZMod N, (p^(a+1)*r^(c+1)).Coprime z.val ∧ 0<nu S z) ∧
    2*((U S (p^(a+1)*q^(b+1))).card + (U S (p^(a+1)*r^(c+1))).card) ≤ S.card^2 := by
  have dp : p∣N := by
    rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q∣N := by
    rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have dr : r∣N := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  obtain ⟨x,h⟩ := mix a b hp hq dp dq ps i j (by intro x hx; specialize cen x hx; tauto)
  obtain ⟨y,g⟩ := mix a c hp hr dp dr ps i k (by intro x hx; specialize cen x hx; tauto)
  refine ⟨x,y,?_⟩
  let A := S.filter fun x => (x.val:ZMod p)=i
  let B := S.filter fun x => (x.val:ZMod p)≠i
  let X := U S (p^(a+1)*q^(b+1))
  let Y := U S (p^(a+1)*r^(c+1))
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z zx zy
    obtain ⟨⟨u,v⟩,w,t⟩ := h z zx
    have d := (g z zy).2.2
    have h1 := cen _ u
    have h2 := cen _ v
    grind
  have cap : X ∪ Y ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    intro z hz
    simp only [mem_union,mem_product,A,B,mem_filter]
    rcases mem_union.mp hz with hx|hy
    · have h' := h _ hx
      grind
    · have g' := g _ hy
      grind
  have le := (card_le_card cap).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis,card_product,card_product] at le
  have add : A.card+B.card=S.card := card_filter_add_card_filter_not ..
  change 2*(X.card+Y.card)≤S.card^2
  rw [← add]
  nlinarith [sq_nonneg ((A.card:ℤ)-(B.card:ℤ))]

end Mixed

/-!
# Intersecting triples from zero unit multiplicity

Modulo the largest prime we get three distinct projected values by
lifting the multiplier two. For three such points, a repeated pair of
first coordinates must occur. Two points agreeing in the first two
coordinates force a common center for all three lines.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Axes
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma triple {r : ℕ} (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a,ha⟩ := non
  obtain ⟨b,hb,hb'⟩ := split hr d hs (x:=a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ):ZMod r) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := by
    rw [show f u = ↑(ZMod.unitsMap d u) from rfl,hu]
    rfl
  have v : 0 < nu S (↑u*(a-b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  obtain ⟨⟨c,e⟩,m⟩ := card_pos.mp v
  obtain ⟨m,ce⟩ := mem_filter.mp m
  obtain ⟨hc,he⟩ := mem_product.mp m
  have W : 2*(f a-f b)=f c-f e := by
    change ↑u*(a-b)=c-e at ce
    have H := congrArg f ce
    rwa [map_mul,u2,map_sub,map_sub] at H
  refine ⟨a,ha,b,hb,?_⟩
  by_contra! h
  have alt (x) (hx : x∈S) : f a=f x ∨ f b=f x := by
    by_cases w : f a=f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k|k <;> rcases alt e he with l|l <;> rw [← k,← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x=f y ∨ g x=g y ∨ h x=h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i=x ∧ g i=y) ∨ (f i=x ∧ h i=z) ∨ (g i=y ∧ h i=z) := by
  have twin : ∃ a b, f a=f b ∧ g a=g b ∧ h a ≠ h b := by
    obtain ⟨a,b,c,ab,ac,bc⟩ := tri
    obtain ⟨d,hd⟩ := nonf a
    obtain ⟨e,he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a,b,fac,gac,hab⟩ := twin
  obtain ⟨c,hc⟩ := nonf a
  obtain ⟨d,hd⟩ := nong a
  have cover (i) : f i=f a ∨ g i=g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a,g a,h c,fun i => ?_⟩
  grind

theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
  intro N p q r a b c _ hp hq hr pq qr eq S non hs orbit zero
  have dp : p ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have dr : r ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have big : 5 ≤ r := by
    have := hp.two_le
    by_contra! h
    have v : r=4 := by omega
    rw [v] at hr
    norm_num at hr
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  let h := ZMod.castHom dr (ZMod r)
  have pair (x y : ↥S) : f x=f y ∨ g x=g y ∨ h x=h y := by
    by_contra! w
    have cop {l : ℕ} (hl : l.Prime) (d : l ∣ N)
        (ne : ZMod.castHom d (ZMod l) x ≠ ZMod.castHom d (ZMod l) y) :
        (x.val-y.val).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [← map_sub,← ZMod.natCast_zmod_val (x.val-y.val),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    have hh : (x.val-y.val).val.Coprime N := (congrArg (Nat.Coprime (x.val-y.val).val) eq).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(cop hp dp w.1).pow_right _,(cop hq dq w.2.1).pow_right _⟩,(cop hr dr w.2.2).pow_right _⟩)
    have hu : IsUnit (x.val-y.val) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hh
    have nz : 0 < nu S 1 := by
      rw [← orbit hu.unit 1,mul_one,hu.unit_spec]
      exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩,rfl⟩⟩
    exact nz.ne' zero
  obtain ⟨x,hx,y,hy,z,hz,l,m,n⟩ := triple hr big dr non hs orbit
  have t := center (fun i : ↥S => f i) (fun i => g i) (fun i => h i)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hp dp hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hq dq hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    pair ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,l,m,n⟩
  obtain ⟨u,v,w,cov⟩ := t
  refine ⟨u,v,w,fun i hi => ?_⟩
  simpa only [f,g,h,ZMod.castHom_apply,ZMod.cast_eq_val] using cov ⟨i,hi⟩

end Axes

namespace Mixed
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem general : ∀ (N p q r k e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^(k+1)*q^(e+1)*r^(f+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    (∀ Y n : ℕ, 0<Y → ¬p∣Y → S.card*Y^2∣T.card^2*n → S.card*Y∣T.card*n) →
    4*N.totient≤N := by
  intro N p q r k e f _ hp hq hr pq pr qr eq S T hd ps inv z trans
  have ne := hd.1
  have cen : ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
    rcases lt_or_gt_of_ne pq with h|h
    · exact Axes.solve N p q r k e f hp hq hr h qr eq S ne ps inv z
    rcases lt_or_gt_of_ne pr with u|u
    · obtain ⟨j,i,k,c⟩ := Axes.solve N q p r e k f hq hp hr h u
        (by rw [eq,mul_comm (p^(k+1))]) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
    · obtain ⟨j,k,i,c⟩ := Axes.solve N q r p e f k hq hr hp qr u
        (by rw [eq];ring) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
  obtain ⟨i,j,l,c⟩ := cen
  obtain ⟨x,y,h⟩ := total hp hq hr eq ps i j l c
  have qco : q.Coprime (p^(k+1)*r^(f+1)) :=
    (((Nat.coprime_primes hq hp).mpr pq.symm).pow_right _).mul_right
      (((Nat.coprime_primes hq hr).mpr qr.ne).pow_right _)
  have rco : r.Coprime (p^(k+1)*q^(e+1)) :=
    (((Nat.coprime_primes hr hp).mpr pr.symm).pow_right _).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right _)
  have a := pressure hp hr pr (hr.coprime_iff_not_dvd.mp rco)
    (Nat.succ_pos f) eq hd inv z trans x
  have b := pressure hp hq pq (hq.coprime_iff_not_dvd.mp qco)
    (Nat.succ_pos e) (eq.trans (mul_right_comm ..)) hd inv z trans y
  have t := Nat.add_le_add a b
  rw [← mul_add T.card,← two_mul] at t
  apply Nat.le_of_mul_le_mul_left _ hd.1.card_pos
  calc
    _ = 2*(2*(S.card*N.totient)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 t
    _ = _ := mul_left_comm 2 T.card _
    _ ≤ T.card*S.card^2 := Nat.mul_le_mul_left _ h
    _ = S.card*(S.card*T.card) := by ring
    _ = S.card*N := congrArg (S.card*·) (card_mul_card_eq hd)

theorem solve : ∀ (N p q r k e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    e≤1 → f≤1 → N=p^(k+1)*q^(e+1)*r^(f+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    (∀ Y n : ℕ, 0<Y → ¬p∣Y → S.card*Y^2∣T.card^2*n → S.card*Y∣T.card*n) →
    4*N.totient≤N := by
  intro N p q r k e f _ hp hq hr pq pr qr _ _
  exact general N p q r k e f hp hq hr pq pr qr

end Mixed

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := Mixed.solve
