import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1
import Mathlib

/-!
# A Fourier shift on prime-power cyclic groups

For h=N/p, subtract the squared character sum at y+h from that
at y. All differences divisible by p drop out. On the other
differences the multiplicity is constant. Thus only y=0 and y=-h
can give nonzero changes. The value at zero forces both set sizes
to be the square root of N and the unit multiplicities to equal one.
Formal duality transfers the shift law to the difference counts.
-/

namespace PowerFourier
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}
private noncomputable def energy (S : Finset (ZMod N)) (y : ZMod N) : ℝ :=
  ‖∑ s ∈ S, chi N y s‖ ^ 2

private lemma unit_value {p m : ℕ} (hp : p.Prime) (e : N=p^(m+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y)
    (x : ZMod N) (hx : ¬ p ∣ x.val) : nu S x = nu S 1 := by
  have cop : x.val.Coprime N := by
    exact (congrArg (Nat.Coprime x.val) e).mpr (((hp.coprime_iff_not_dvd.mpr hx).symm).pow_right _)
  have un : IsUnit x := by
    simpa using (ZMod.isUnit_iff_coprime x.val N).mpr cop
  simpa only [mul_one,un.unit_spec] using us un.unit 1

private lemma positive {p m : ℕ} (hp : p.Prime) (e : N=p^(m+1))
    (hs : IsPrimitive S) (non : S.Nonempty)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) :
    0 < nu S 1 := by
  have d : p ∣ N := by rw [e,pow_succ]; exact dvd_mul_left _ _
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    have := ZMod.one_eq_zero_iff.mp mem
    exact hp.ne_one this
  obtain ⟨s,h⟩ := non
  have bad := hs.1 H proper s
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  have nd : ¬ p ∣ (t-s).val := by
    intro div
    apply ne
    change f (t-s) = 0
    rw [← ZMod.natCast_zmod_val (t-s),map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr div
  rw [← unit_value hp e us (t-s) nd]
  exact Finset.card_pos.mpr ⟨(t,s),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ht,h⟩,rfl⟩⟩

private lemma shift {p m : ℕ} (hp : p.Prime) (e : N=p^(m+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y)
    (y : ZMod N) :
    (energy S y : ℂ) - energy S (y+((N/p:ℕ):ZMod N)) =
      (nu S 1 : ℂ) * ((if y=0 then (N:ℂ) else 0) -
        (if y+((N/p:ℕ):ZMod N)=0 then (N:ℂ) else 0)) := by
  let h : ZMod N := (N/p:ℕ)
  have pd : p ∣ N := by rw [e,pow_succ]; exact dvd_mul_left _ _
  have ortho (w : ZMod N) :
      ∑ x : ZMod N, chi N w x = if w=0 then (N:ℂ) else 0 := by
    simp_rw [chi_symm (N:=N) w]
    exact sum_chi_eq w
  unfold energy
  rw [Complex.ofReal_pow,Complex.ofReal_pow,norm_sq_sum_chi_eq,norm_sq_sum_chi_eq,
    ← ortho,← ortho,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  by_cases d : p ∣ x.val
  · have zero : x*h=0 := by
      obtain ⟨k,ek⟩ := d
      unfold h
      rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul,ek,mul_comm p,
        mul_assoc,Nat.mul_div_cancel' pd,Nat.cast_mul,ZMod.natCast_self,mul_zero]
    have triv : chi N h x = 1 := by
      rw [chi_eq_exp_of_intCast h x 0 (by rw [Int.cast_zero,zero])]
      simp
    rw [chi_add_left,triv,mul_one,sub_self,mul_zero,mul_zero]
  · rw [unit_value hp e us x d]

private lemma initial {p m : ℕ} (hp : p.Prime) (e : N=p^(m+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) :
    (S.card:ℝ)^2 - energy S ((N/p:ℕ):ZMod N) = (nu S 1:ℝ)*N := by
  have pos := NeZero.pos N
  have lt : N/p<N := Nat.div_lt_self pos hp.one_lt
  have dp : p≤N := Nat.le_of_dvd pos (by rw [e,pow_succ]; exact dvd_mul_left _ _)
  have nz : ((N/p:ℕ):ZMod N) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos dp hp.pos) lt
  have ez : energy S 0 = (S.card:ℝ)^2 := by simp [energy,chi_zero_left]
  have z := shift hp e us 0
  rw [zero_add,ez,if_pos rfl,if_neg nz,sub_zero] at z
  exact_mod_cast z

private lemma size {p m : ℕ} (hp : p.Prime) (e : N=p^(m+1))
    (hs : IsPrimitive S) (non : S.Nonempty)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) :
    N ≤ nu S 1*N ∧ nu S 1*N ≤ S.card^2 := by
  refine ⟨Nat.le_mul_of_pos_left N (positive hp e hs non us),?_⟩
  have z := initial hp e us
  have a : 0 ≤ energy S ((N/p:ℕ):ZMod N) := sq_nonneg _
  have g : (nu S 1:ℝ)*N ≤ (S.card:ℝ)^2 := by linarith
  exact_mod_cast g

theorem solve : ∀ (N p m : ℕ) [NeZero N], p.Prime → N=p^(m+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      S.card^2=N ∧ (∀ y : ZMod N, ¬ p ∣ y.val → nu S y=1) ∧
      nu S ((N/p:ℕ) : ZMod N)=0 ∧
      ∀ y : ZMod N, y≠0 → y+((N/p:ℕ) : ZMod N)≠0 →
        nu S y=nu S (y+((N/p:ℕ) : ZMod N)) := by
  intro N p m _ hp e S T ht hs ht' us ut
  have pos := NeZero.pos N
  have card := card_mul_card_eq ht
  obtain ⟨s1,s2⟩ := size hp e hs ht.1 us
  obtain ⟨t1,t2⟩ := size hp e ht' ht.2.1 ut
  have sc := ht.1.card_pos
  have tc := ht.2.1.card_pos
  have eq : S.card=T.card := by
    rcases lt_trichotomy S.card T.card with l|l|l
    · nlinarith
    · exact l
    · nlinarith
  have sq : S.card^2=N := by rw [pow_two]; exact (congrArg (S.card * ·) eq).trans card
  have sqt : T.card^2=N := by rwa [← eq]
  have sn : nu S 1=1 := Nat.eq_of_mul_eq_mul_right pos (by omega)
  have tn : nu T 1=1 := Nat.eq_of_mul_eq_mul_right pos (by omega)
  refine ⟨sq,fun y hy => (unit_value hp e us y hy).trans sn,?_,?_⟩
  · have a := initial hp e ut
    rw [tn,Nat.cast_one,one_mul] at a
    have r : (T.card:ℝ)^2=N := by exact_mod_cast sqt
    have val : energy T ((N/p:ℕ):ZMod N)=0 := by linarith
    have f := (isFormallyDual_symm ht).2.2 ((N/p:ℕ):ZMod N)
    change (S.card:ℝ)*energy T _ = _ at f
    rw [val,mul_zero] at f
    have w := (mul_eq_zero.mp f.symm).resolve_left (by positivity)
    exact_mod_cast w
  · intro y hy yh
    have a := shift hp e ut y
    rw [if_neg hy,if_neg yh,sub_self,mul_zero,sub_eq_zero] at a
    have ev := Complex.ofReal_injective a
    have defn (z : ZMod N) :
        (S.card:ℝ)*energy T z=(T.card:ℝ)^2*nu S z := (isFormallyDual_symm ht).2.2 z
    have w := defn y
    rw [ev, defn] at w
    have d := mul_left_cancel₀ (by positivity : (T.card:ℝ)^2≠0) w.symm
    exact_mod_cast d

end PowerFourier

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1.H2 := PowerFourier.solve
