import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Filtered Parseval for a set or its projection onto a cyclic quotient.
The latter counts collisions with their actual multiplicities.
Proof by Codex d6d80914 using the earlier StrongPhase argument.
-/

namespace LinearLocal

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N]
private def units (N : ℕ) [NeZero N] :=
  univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))

private lemma total (N : ℕ) [NeZero N] : (units N).card = N.totient := by
  rw [units,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]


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



private lemma multi {p : ℕ} (d : p∣N) (A : Finset (ZMod N))
    (miss : ∀ y : ZMod N, p*y∉A) (F : ZMod N → ℝ)
    (hf : ∀ y, 0≤F y) :
    ∑ y : ZMod N, F (p*y) ≤ (p:ℝ) * ∑ y ∈ univ \ A, F y := by
  obtain ⟨m,hm⟩ := d
  have : NeZero m := ⟨by intro h; exact NeZero.ne N (by rw [hm,h,mul_zero])⟩
  have pp := Nat.pos_of_dvd_of_pos (show p∣N from ⟨m,hm⟩) (NeZero.pos N)
  let dm : m ∣ N := ⟨p,hm.trans (mul_comm ..)⟩
  let f := ZMod.castHom dm (ZMod m)
  have mem : ∀ y ∈ univ, (p:ZMod N)*y ∈ univ \ A :=
    fun y _ => mem_sdiff.mpr ⟨mem_univ _,miss y⟩
  rw [← sum_fiberwise_of_maps_to mem,mul_sum]
  refine sum_le_sum fun z _ => ?_
  let B := univ.filter fun y : ZMod N => p*y=z
  have le : B.card ≤ p := by
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have eq := blocks dm p (hm.trans (mul_comm ..)) (f x)
    refine le_trans (card_le_card ?_) eq.le
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : (p:ZMod N)*y=p*x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    rw [← sub_eq_zero,← mul_sub,← ZMod.natCast_zmod_val (y-x),← Nat.cast_mul,
       ZMod.natCast_eq_zero_iff] at e
    conv_lhs at e => rw [hm]
    have t := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left pp e)
    rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub] at t
    exact sub_eq_zero.mp t
  change (∑ y ∈ B, F (p*y)) ≤ _
  rw [sum_congr rfl (show ∀ y∈B, F (p*y)=F z from fun y hy => congrArg F (mem_filter.mp hy).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (hf z)


private lemma pl {ι : Type} (E : Finset ι) (g : ι → ZMod N) (p : ℕ) :
    ∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) (g x)‖^2 =
    (N:ℝ)*((E ×ˢ E).filter fun z => (p:ZMod N)*(g z.1-g z.2)=0).card := by
  have point (y : ZMod N) :
      ((‖∑ x ∈ E,chi N (p*y) (g x)‖:ℝ):ℂ)^2 =
      ∑ z ∈ E ×ˢ E,chi N y (p*(g z.1-g z.2)) := by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,
      star_sum,Finset.sum_mul_sum,← Finset.sum_product']
    refine sum_congr rfl fun z _ => ?_
    rw [← chi_sub_right]
    apply (chi_eq_exp_of_intCast _ _ (((g z.1-g z.2)*(p*y)).val:ℤ) (by simp)).trans
    exact (chi_eq_exp_of_intCast _ _ _ (by simp;ring)).symm
  apply Complex.ofReal_injective
  push_cast
  simp_rw [point]
  rw [sum_comm]
  simp_rw [sum_chi_eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private lemma portion {ι : Type} (E : Finset ι) (g : ι → ZMod N) {p C : ℕ}
    (d : p∣N) (A : Finset (ZMod N)) (miss : ∀ y : ZMod N, p*y∉A)
    (h : ∀ y ∈ A, ‖∑ x ∈ E,chi N y (g x)‖^2=(C:ℝ)) :
    p*A.card*C ≤ (p-1)*N*((E ×ˢ E).filter fun z => g z.1=g z.2).card := by
  let F (y : ZMod N) := ‖∑ x ∈ E,chi N y (g x)‖^2
  let L := (E ×ˢ E).filter fun z => g z.1=g z.2
  have v : ∑ y ∈ A,F y=(A.card:ℝ)*C := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl h
  have all : ∑ y,F y=(N:ℝ)*L.card := by
    simpa [F,L,sub_eq_zero] using pl E g 1
  have low := multi d A miss F (fun y => sq_nonneg _)
  have b : (N:ℝ)*L.card ≤ p*∑ y ∈ univ \ A,F y := by
    refine le_trans ?_ low
    change _ ≤ ∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) (g x)‖^2
    rw [pl]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,by rw [e,sub_self,mul_zero]⟩
  have s := sum_sdiff (f:=F) (subset_univ A)
  rw [v,all] at s
  have t := add_le_add_left b ((p:ℝ)*((A.card:ℝ)*C))
  rw [← mul_add,s] at t
  have m : N*L.card+p*(A.card*C) ≤ p*(N*L.card) := by exact_mod_cast t
  change _ ≤ (p-1)*N*L.card
  rw [mul_assoc (p-1),Nat.sub_mul,one_mul,mul_assoc p]
  omega

private lemma dis {M p : ℕ} (d : M∣N) (hp : p.Prime) (div : p∣M) (y : ZMod N) :
    ¬ ((p:ZMod N)*y).val.Coprime M := by
  intro h
  have v := hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right div).symm
  apply v
  rw [← ZMod.natCast_eq_zero_iff]
  let f := ZMod.castHom (div.trans d) (ZMod p)
  rw [← map_natCast f,ZMod.natCast_zmod_val,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem filtered :
    ∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*E.card := by
  intro N M p C _ _ dm hp div E norm
  obtain ⟨k,e⟩ := dm
  have d : M∣N := ⟨k,e⟩
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y : ZMod N => y.val.Coprime M
  have ok (y) : y ∈ A ↔ f y ∈ units M := by
    simp only [A,mem_filter,mem_univ,true_and,← ZMod.isUnit_iff_coprime,← map_natCast f,
      ZMod.natCast_zmod_val,units,mem_image]
    exact ⟨fun h => ⟨h.unit,h.unit_spec⟩,fun ⟨u,e⟩ => e ▸ u.isUnit⟩
  have size : A.card=M.totient*k := by
    rw [card_eq_sum_card_fiberwise (s:=A) (t:=units M) (f:=f) (fun y hy => (ok y).mp hy)]
    have count (x) (hx : x∈units M) : (A.filter fun y => f y=x).card=k := by
      have eq : (A.filter fun y => f y=x)=univ.filter fun y => f y=x := by
        ext y
        simp only [mem_filter,ok,mem_univ,true_and]
        exact ⟨And.right,fun e => ⟨by rwa [e],e⟩⟩
      rw [eq]
      exact blocks d k e x
    rw [sum_const_nat count,total]
  have b := portion E id (C:=C) (div.trans d) A
    (fun y h => dis d hp div y (mem_filter.mp h).2)
    (fun y h => norm y (mem_filter.mp h).2)
  have ex : ((E ×ˢ E).filter fun z => id z.1=id z.2).card=E.card := by
    rw [← nu_zero_eq E]
    simp [nu,eq_comm,sub_eq_zero]
  rw [ex,size] at b
  have kp : 0<k := Nat.pos_of_ne_zero (fun z => NeZero.ne N (by rw [e,z,mul_zero]))
  apply Nat.le_of_mul_le_mul_right _ kp
  calc
    _ = p*(M.totient*k)*C := by ring
    _ ≤ _ := b
    _ = _ := by
      conv => lhs;lhs;rhs;rw [e]
      ring

theorem projected :
    ∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*((E ×ˢ E).filter fun z => z.1.val%M=z.2.val%M).card := by
  intro N M p C _ _ _ hp div E norm
  have b := portion E (fun x => (x.val:ZMod M)) (C:=C) div (units M) (by
    intro y h
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    exact dis (dvd_refl M) hp div y (by rw [← hu]; exact ZMod.val_coe_unit_coprime u))
    (by intro y hy; obtain ⟨u,_,rfl⟩ := mem_image.mp hy;exact norm u)
  simp only [total,ZMod.natCast_eq_natCast_iff,Nat.ModEq] at b
  exact b

end LinearLocal

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := ⟨LinearLocal.filtered, LinearLocal.projected⟩
