import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
If S has no unit difference, the Fourier transform of T vanishes
on units. Project the indicator of T, weighted by a character y,
onto a prime power Q. When y is prime to the complementary factor,
either y is a unit or this projection has Fourier support at
multiples of q. Its total is q times an algebraic integer.
-/

namespace Gain
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}
private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)


private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N/M*t.val:ℕ):ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val:ZMod M)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  have z : ((↑(y.val*t.val:ℕ):ℤ):ZMod M) = f y*t := by
    rw [Int.cast_natCast,Nat.cast_mul,link,ZMod.natCast_zmod_val]
  let L : ℕ := N/M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val*(L*t.val)):ℤ)) (by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,L]),chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N:ℂ)=↑(N/M:ℕ)*(M:ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N/M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N/M:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M=m*p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x=ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x)=chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y-x).val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast a,ZMod.natCast_zmod_val,map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y-x)*j=0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y-x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y-x)=1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero,z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y+(y-x) by abel]
  rw [chi_add_right,u,mul_one]

omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
    (M:ℂ)*(∑ u ∈ S with f u=x, chi N y u) =
      ∑ j : ZMod M, (∑ u ∈ S, chi N y u * chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul,mul_assoc,← chi_add_right]
  rw [sum_comm]
  simp_rw [← mul_sum,sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [sum_filter,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp [mul_comm]

private lemma shift {m q b : ℕ} (e : N=m*q^(b+1)) (hq : q.Prime)
    (co : ¬ q∣m) (y : ZMod N) (hy : m.Coprime y.val) (dv : q ∣ y.val)
    (i : ℕ) (hi : ¬q ∣ i) : IsUnit (y+((m*i:ℕ):ZMod N)) := by
  have a : (y.val+m*i).Coprime m := by
    simpa [Nat.coprime_add_mul_right_right] using hy.symm
  have c : (y.val+m*i).Coprime q := by
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd,← Nat.dvd_add_iff_right dv]
    exact fun h => (hq.dvd_mul.mp h).elim co hi
  have h : (y.val+m*i).Coprime N := by
    conv => rhs; rw [e]
    exact a.mul_right (c.pow_right _)
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using
    (ZMod.isUnit_iff_coprime _ _).mpr h

private lemma vanish (hd : IsFormallyDual S T) {m q b : ℕ} (hq : q.Prime) (co : ¬ q∣m)
    (un : ∀ u : (ZMod N)ˣ, nu S u=0)
    (d : M ∣ N) (e : N=m*M) (eM : M=q^(b+1)) (y : ZMod N) (hy : m.Coprime y.val)
    (dv : q ∣ y.val) (j : ZMod M) (hj : ¬ q ∣ j.val) :
    ∑ u ∈ T, chi N y u * chi M j (ZMod.castHom d (ZMod M) u)=0 := by
  let z := ((N/M*j.val:ℕ):ZMod N)
  have hz : IsUnit (y+z) := by
    unfold z
    rw [show N/M=m by rw [e,Nat.mul_div_cancel _ (NeZero.pos M)]]
    exact shift (e.trans (congrArg (m*·) eM)) hq co y hy dv j.val hj
  have h := (isFormallyDual_symm hd).2.2 (y+z)
  rw [show nu S (y+z)=0 from un hz.unit,Nat.cast_zero,mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  refine (sum_congr rfl ?_).trans zf
  intro u _
  rw [chi_add_left,← wave d j u]

private lemma factor {m q b : ℕ} (hq : q.Prime) (co : ¬ q∣m) (e : N=m*q^(b+1))
    (hd : IsFormallyDual S T) (un : ∀ u : (ZMod N)ˣ, nu S u=0)
    (y : ZMod N) (hy : m.Coprime y.val) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (∑ u ∈ T, chi N y u) = (q:ℂ)*c := by
  by_cases dv : q ∣ y.val
  case neg =>
    have hz : IsUnit y := by
      have cp : y.val.Coprime N := by
        conv => rhs; rw [e]
        exact hy.symm.mul_right ((hq.coprime_iff_not_dvd.mpr dv).symm.pow_right _)
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr cp
    have h := (isFormallyDual_symm hd).2.2 y
    rw [show nu S y=0 from un hz.unit,Nat.cast_zero,mul_zero] at h
    have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
    exact ⟨0,isIntegral_zero,by rw [mul_zero]; exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let M := q^(b+1)
  have : NeZero M := ⟨pow_ne_zero _ hq.ne_zero⟩
  have d : M ∣ N := ⟨m,e.trans (mul_comm ..)⟩
  have l : M=q^b*q := pow_succ _ _
  have g : q^b ∣ M := ⟨q,l⟩
  let f := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom g (ZMod (q^b))
  let B (i : ZMod M) := ∑ u ∈ T with f u=i, chi N y u
  let repr (i : ZMod (q^b)) := (i.val:ZMod M)
  have eq (x : ZMod M) (i : ZMod (q^b)) (h : a x=i) : B x=B (repr i) := by
    have A : a x=a (repr i) := by simp only [repr,map_natCast,ZMod.natCast_zmod_val,h]
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M:ℂ) ≠ 0)
    unfold B
    rw [inv,inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : q ∣ j.val
    · rw [flat g l A j hj]
    · have h0 : ∑ u ∈ T, chi N y u * chi M j (f u)=0 :=
        vanish hd hq co un d e rfl y hy dv j hj
      rw [h0,zero_mul,zero_mul]
  refine ⟨∑ i, B (repr i),?_,?_⟩
  · apply IsIntegral.sum
    intro i _
    apply IsIntegral.sum
    intro u _
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  rw [← sum_fiberwise T f,← sum_fiberwise univ a,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have size := blocks g q l i
  conv => rhs; lhs; arg 1; rw [← size]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => eq x i (mem_filter.mp hx).2


theorem gain :
    ∀ (N q m b : ℕ) [NeZero N], q.Prime → ¬ q∣m → N=m*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → (∀ u : (ZMod N)ˣ, nu S u=0) →
    ∀ y : ZMod N, m.Coprime y.val → S.card*q^2 ∣ T.card^2*nu S y := by
  intro N q m b _ hq co e S T hd un y hy
  obtain ⟨c,hc,eq⟩ := factor hq co e hd un y hy
  let f : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  apply integer_test (Nat.mul_pos hd.1.card_pos (pow_pos hq.pos 2)) (c * starRingEnd ℂ c)
  · exact hc.mul (IsIntegral.map (A:=ℤ) f hc)
  have he := (isFormallyDual_symm hd).2.2 y
  rw [eq,norm_mul,Complex.norm_natCast,mul_pow,← mul_assoc,Complex.sq_norm] at he
  rw [Complex.mul_conj]
  exact_mod_cast he

end Gain

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := Gain.gain
