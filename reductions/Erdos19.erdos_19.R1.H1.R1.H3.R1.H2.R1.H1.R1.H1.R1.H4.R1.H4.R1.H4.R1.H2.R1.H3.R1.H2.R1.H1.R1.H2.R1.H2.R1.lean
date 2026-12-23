import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace K6Eng
open Finset
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private def cWt6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  ∑ B∈Finset.univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSz6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  (Finset.univ.filter (fun B : ↑L3=>f B=c)).card
private lemma exists_surj_k6_of_k6 {L3 : Finset B13} (hge6 : 6≤ L3.card)
    (c0 : ↑L3→ Fin 6)
    (hc0 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c0 A≠c0 B) :
    ∃ f : ↑L3→ Fin 6,
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)∧
      (∀ c : Fin 6,1≤ cSz6 f c):=by
  let emptyCnt (g : ↑L3→ Fin 6) : ℕ:=(Finset.univ.filter fun c : Fin 6=>cSz6 g c=0).card
  suffices ∀ n : ℕ,∀ g : ↑L3→ Fin 6,
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ g A≠g B) →
      emptyCnt g=n →
      ∃ f : ↑L3→ Fin 6,
        (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)∧
        (∀ c : Fin 6,1≤ cSz6 f c) by
    exact this (emptyCnt c0) c0 hc0 rfl
  intro n
  induction n with
  | zero =>
    intro g hg h0
    refine ⟨g,hg,fun c=>?_⟩
    by_contra hlt
    have hzc : cSz6 g c=0:=by omega
    have hpos : 0 < emptyCnt g:=card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hzc⟩⟩
    omega
  | succ k ih =>
    intro g hg hk
    have hne_e : (Finset.univ.filter fun c : Fin 6=>cSz6 g c=0).Nonempty :=
      card_pos.mp (by dsimp only [emptyCnt] at hk;omega)
    obtain ⟨ce,hce_mem⟩:=hne_e
    have hce0 : cSz6 g ce=0:=(mem_filter.mp hce_mem).2
    have hsum : ∑ c : Fin 6,cSz6 g c=L3.card:=by
      have hpart:=Finset.card_eq_sum_card_fiberwise (f:=g) (s:=(Finset.univ : Finset (↑L3)))
        (t:=(Finset.univ : Finset (Fin 6))) (fun _ _=>mem_univ _)
      rw [card_univ,Fintype.card_coe] at hpart
      exact hpart.symm
    have hex_ge2 : ∃ cb : Fin 6,2≤ cSz6 g cb:=by
      by_contra hle1
      push Not at hle1
      have hsum_le : ∑ c : Fin 6,cSz6 g c≤ 5:=by
        have hs:=add_sum_erase Finset.univ (fun c : Fin 6=>cSz6 g c) (mem_univ ce)
        have hrest : ∑ c∈Finset.univ.erase ce,cSz6 g c≤ ∑ _c∈Finset.univ.erase ce,1 :=
          sum_le_sum fun c _=>by have:=hle1 c;omega
        rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ ce),card_univ,Fintype.card_fin] at hrest
        omega
      omega
    obtain ⟨cb,hcb2⟩:=hex_ge2
    have hne_cb : cb≠ce:=by intro h;subst h;omega
    obtain ⟨A,hA_mem⟩:=card_pos.mp (by omega : 0 < cSz6 g cb)
    have hAg : g A=cb:=(mem_filter.mp hA_mem).2
    let g' : ↑L3→ Fin 6:=fun X=>if X=A then ce else g X
    have hg' : ∀ X Y : ↑L3,X≠Y→ (X.1∩Y.1).Nonempty→ g' X≠g' Y:=by
      intro X Y hXY hint;dsimp only [g']
      have hnone_ce : ∀ Z : ↑L3,g Z≠ce:=fun Z hZ=>by
        have : 0 < cSz6 g ce:=card_pos.mpr ⟨Z,mem_filter.mpr ⟨mem_univ _,hZ⟩⟩
        omega
      by_cases hXA : X=A <;> by_cases hYA : Y=A
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [if_pos hXA,if_neg hYA];exact (hnone_ce Y).symm
      · rw [if_neg hXA,if_pos hYA];exact hnone_ce X
      · rw [if_neg hXA,if_neg hYA];exact hg X Y hXY hint
    have hsz_ce' : cSz6 g' ce=1:=by
      have heq : (Finset.univ.filter fun X : ↑L3=>g' X=ce)={A}:=by
        ext X;simp only [g',mem_filter,mem_univ,true_and,mem_singleton]
        by_cases hXA : X=A
        · simp [hXA]
        · simp only [hXA,iff_false]
          intro hXce
          have : 0 < cSz6 g ce:=card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,hXce⟩⟩
          omega
      change (Finset.univ.filter fun X : ↑L3=>g' X=ce).card=1
      rw [heq,card_singleton]
    have hsz_cb' : cSz6 g' cb+1=cSz6 g cb:=by
      have heq : (Finset.univ.filter fun X : ↑L3=>g X=cb) =
          insert A (Finset.univ.filter fun X : ↑L3=>g' X=cb):=by
        ext X;simp only [g',mem_filter,mem_univ,true_and,mem_insert]
        by_cases hXA : X=A
        · subst hXA;simp [hAg,hne_cb.symm]
        · simp [hXA]
      have hnot : A∉(Finset.univ.filter fun X : ↑L3=>g' X=cb):=by
        simp [g',hne_cb.symm]
      have hc:=congrArg Finset.card heq
      rw [card_insert_of_notMem hnot] at hc
      change (Finset.univ.filter fun X : ↑L3=>g' X=cb).card+1 =
        (Finset.univ.filter fun X : ↑L3=>g X=cb).card
      omega
    have hsz_oth : ∀ c : Fin 6,c≠ce→ c≠cb→ cSz6 g' c=cSz6 g c:=by
      intro c h1 h2;unfold cSz6;congr 1;ext X
      simp only [g',mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp [h1.symm,hAg,h2.symm]
      · simp [hXA]
    have hempty' : emptyCnt g'=k:=by
      have heq : (Finset.univ.filter fun c : Fin 6=>cSz6 g c=0) =
          insert ce (Finset.univ.filter fun c : Fin 6=>cSz6 g' c=0):=by
        ext c;simp only [mem_filter,mem_univ,true_and,mem_insert]
        by_cases hce : c=ce
        · subst hce;simp [hce0]
        · by_cases hcb : c=cb
          · subst hcb;simp [hne_cb];omega
          · rw [hsz_oth c hce hcb];simp [hce]
      have hnot : ce∉(Finset.univ.filter fun c : Fin 6=>cSz6 g' c=0):=by
        simp [hsz_ce']
      have hc:=congrArg Finset.card heq
      rw [card_insert_of_notMem hnot] at hc
      dsimp only [emptyCnt] at hk ⊢;omega
    exact ih g' hg' hempty'
private theorem k6_max2_of_surj_max_wsq {L3 : Finset B13}
    (hge9 : 9≤ L3.card)
    (hb34 : ∀ B∈L3,3≤ B.card∧B.card≤ 4)
    (f : ↑L3→ Fin 6)
    (hfsurj : ∀ c : Fin 6,1≤ cSz6 f c)
    (hsz_le2 : ∀ c : Fin 6,cSz6 f c≤ 2)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 f a→ ∀ A : ↑L3,f A=a →
      cWt6 f a < cWt6 f b+A.1.card→ ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 f a=1→ 2≤ cSz6 f d →
      ∀ A : ↑L3,f A=a→ ∀ C : ↑L3,f C=d →
      C.1.card*(cWt6 f d - C.1.card) < A.1.card*cWt6 f b →
      ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty) :
    ∀ c : Fin 6,2≤ cSz6 f c →
      ∀ A : ↑L3,f A≠c→ ∃ B : ↑L3,f B=c∧(A.1∩B.1).Nonempty:=by
  intro b hb2 A hAne
  let a:=f A
  have hab : a≠b:=hAne
  have hwt_bounds : ∀ c : Fin 6,3*cSz6 f c≤ cWt6 f c∧cWt6 f c≤ 4*cSz6 f c:=by
    intro c;unfold cWt6 cSz6
    constructor
    · calc 3*(Finset.univ.filter fun B : ↑L3=>f B=c).card
          = ∑ _B∈Finset.univ.filter (fun B : ↑L3=>f B=c),3:=by rw [sum_const,smul_eq_mul,mul_comm]
        _≤ ∑ B∈Finset.univ.filter (fun B : ↑L3=>f B=c),B.1.card :=
            sum_le_sum fun B _=>(hb34 B.1 B.2).1
    · calc ∑ B∈Finset.univ.filter (fun B : ↑L3=>f B=c),B.1.card
          ≤ ∑ _B∈Finset.univ.filter (fun B : ↑L3=>f B=c),4 :=
            sum_le_sum fun B _=>(hb34 B.1 B.2).2
        _=4*(Finset.univ.filter fun B : ↑L3=>f B=c).card:=by rw [sum_const,smul_eq_mul,mul_comm]
  have hwb_ge6 : 6≤ cWt6 f b:=by have:=(hwt_bounds b).1;omega
  have hA34:=hb34 A.1 A.2
  by_cases ha2 : 2≤ cSz6 f a
  · have hwa_le8 : cWt6 f a≤ 8:=by have:=(hwt_bounds a).2;have:=hsz_le2 a;omega
    exact hhit1 a b hab ha2 A rfl (by omega)
  · have ha1 : cSz6 f a=1:=by have:=hfsurj a;omega
    have hsum : ∑ c : Fin 6,cSz6 f c=L3.card:=by
      have hpart:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=(Finset.univ : Finset (↑L3)))
        (t:=(Finset.univ : Finset (Fin 6))) (fun _ _=>mem_univ _)
      rw [card_univ,Fintype.card_coe] at hpart;exact hpart.symm
    have hex_d : ∃ d : Fin 6,d≠a∧d≠b∧2≤ cSz6 f d:=by
      by_contra hnone;push Not at hnone
      have hle7 : ∑ c : Fin 6,cSz6 f c≤ 7:=by
        have hs1:=add_sum_erase Finset.univ (fun c : Fin 6=>cSz6 f c) (mem_univ a)
        have hs2:=add_sum_erase (Finset.univ.erase a) (fun c : Fin 6=>cSz6 f c)
          (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)
        have hrest : ∑ c∈(Finset.univ.erase a).erase b,cSz6 f c ≤
            ∑ _c∈(Finset.univ.erase a).erase b,1:=by
          refine sum_le_sum fun c hc=>?_
          have hcb:=(mem_erase.mp hc).1
          have hca:=(mem_erase.mp (mem_erase.mp hc).2).1
          have:=hnone c hca hcb;omega
        rw [sum_const,smul_eq_mul,mul_one,
            card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
            card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at hrest
        have:=hsz_le2 b
        omega
      omega
    obtain ⟨d,hda,hdb,hd2⟩:=hex_d
    obtain ⟨C,hCmem⟩:=card_pos.mp (by omega : 0 < cSz6 f d)
    have hCd : f C=d:=(mem_filter.mp hCmem).2
    have hC34:=hb34 C.1 C.2
    have hwd_le8 : cWt6 f d≤ 8:=by have:=(hwt_bounds d).2;have:=hsz_le2 d;omega
    have hsub_le4 : cWt6 f d - C.1.card≤ 4:=by
      have hrest : cWt6 f d=C.1.card+∑ B∈(Finset.univ.filter fun B : ↑L3=>f B=d).erase C,B.1.card:=by
        unfold cWt6;exact (add_sum_erase _ _ hCmem).symm
      have hcard_er : ((Finset.univ.filter fun B : ↑L3=>f B=d).erase C).card≤ 1:=by
        rw [card_erase_of_mem hCmem];have:=hsz_le2 d;unfold cSz6 at this;omega
      have hsum_er : ∑ B∈(Finset.univ.filter fun B : ↑L3=>f B=d).erase C,B.1.card≤ 4:=by
        calc ∑ B∈(Finset.univ.filter fun B : ↑L3=>f B=d).erase C,B.1.card
            ≤ ∑ _B∈(Finset.univ.filter fun B : ↑L3=>f B=d).erase C,4:=sum_le_sum fun B _=>(hb34 B.1 B.2).2
          _=((Finset.univ.filter fun B : ↑L3=>f B=d).erase C).card*4:=by rw [sum_const,smul_eq_mul]
          _≤ 4:=by omega
      omega
    exact hhit2 a b d hab hda hdb ha1 hd2 A rfl C hCd (by nlinarith)
set_option maxHeartbeats 1200000 in
private theorem k6_hits_of_wsq_max {L3 : Finset B13}
    (hpos : ∀ B∈L3,1≤ B.card)
    (f : ↑L3→ Fin 6)
    (hfprop : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hfsurj : ∀ c : Fin 6,1≤ cSz6 f c)
    (hfmax : ∀ g : ↑L3→ Fin 6,(∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ g A≠g B) →
      (∀ c : Fin 6,∃ B : ↑L3,g B=c) →
      ∑ c : Fin 6,cWt6 g c ^ 2≤ ∑ c : Fin 6,cWt6 f c ^ 2) :
    (∀ (a b : Fin 6),a≠b→ 2≤ cSz6 f a→ ∀ A : ↑L3,f A=a →
      cWt6 f a < cWt6 f b+A.1.card →
      ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty)∧
    (∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 f a=1→ 2≤ cSz6 f d →
      ∀ A : ↑L3,f A=a→ ∀ C : ↑L3,f C=d →
      C.1.card*(cWt6 f d - C.1.card) < A.1.card*cWt6 f b →
      ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty)∧
    (∀ (a b : Fin 6),a≠b→ cSz6 f a=1→ 2≤ cSz6 f b →
      ∀ A : ↑L3,f A=a→ A.1.card=4→ ∀ C : ↑L3,f C=b→ C.1.card=3 →
      3 < cWt6 f b →
      ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty):=by
  have hsing : ∀ (a : Fin 6) (A : ↑L3),cSz6 f a=1→ f A=a →
      (Finset.univ.filter fun X : ↑L3=>f X=a)={A}:=by
    intro a A ha1 hAa
    have hsub : {A}⊆Finset.univ.filter (fun X : ↑L3=>f X=a):=by
      intro X hX;rw [mem_singleton.mp hX];exact mem_filter.mpr ⟨mem_univ _,hAa⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_singleton];exact ha1.le)).symm
  let score (g : ↑L3→ Fin 6) : ℕ:=∑ c : Fin 6,cWt6 g c ^ 2
  refine ⟨?_,?_,?_⟩
  ·
    intro a b hab ha2 A hAa hlt
    by_contra hno;push Not at hno
    let f' : ↑L3→ Fin 6:=fun X=>if X=A then b else f X
    have hf'prop : ∀ X Y : ↑L3,X≠Y→ (X.1∩Y.1).Nonempty→ f' X≠f' Y:=by
      intro X Y hXY hint;dsimp only [f']
      by_cases hXA : X=A <;> by_cases hYA : Y=A
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [if_pos hXA,if_neg hYA];subst hXA
        intro hYb;exact hint.ne_empty (hno Y hYb.symm)
      · rw [if_neg hXA,if_pos hYA];subst hYA
        intro hXb;exact hint.ne_empty (by rw [inter_comm];exact hno X hXb)
      · rw [if_neg hXA,if_neg hYA];exact hfprop X Y hXY hint
    have hcls_b : (Finset.univ.filter fun X : ↑L3=>f' X=b) =
        insert A (Finset.univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp
      · simp [hXA]
    have hnotA_b : A∉(Finset.univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_a : (Finset.univ.filter fun X : ↑L3=>f X=a) =
        insert A (Finset.univ.filter fun X : ↑L3=>f' X=a):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp [hAa,hab.symm]
      · simp [hXA]
    have hnotA_a : A∉(Finset.univ.filter fun X : ↑L3=>f' X=a):=by simp [f',hab.symm]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b →
        (Finset.univ.filter fun X : ↑L3=>f' X=c) =
        (Finset.univ.filter fun X : ↑L3=>f X=c):=by
      intro c h1 h2;ext X;simp only [f',mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp [h2.symm,hAa,h1.symm]
      · simp [hXA]
    have hf'surj : ∀ c : Fin 6,1≤ cSz6 f' c:=by
      intro c;unfold cSz6
      by_cases hca : c=a
      · subst hca;have hc:=congrArg Finset.card hcls_a
        rw [card_insert_of_notMem hnotA_a] at hc;unfold cSz6 at ha2;omega
      · by_cases hcb : c=b
        · subst hcb;rw [hcls_b,card_insert_of_notMem hnotA_b];omega
        · rw [hcls_o c hca hcb];exact hfsurj c
    have hwb' : cWt6 f' b=cWt6 f b+A.1.card:=by
      unfold cWt6;rw [hcls_b,sum_insert hnotA_b];omega
    have hwa' : cWt6 f' a+A.1.card=cWt6 f a:=by
      unfold cWt6;rw [hcls_a,sum_insert hnotA_a];omega
    have hwo' : ∀ c : Fin 6,c≠a→ c≠b→ cWt6 f' c=cWt6 f c:=by
      intro c h1 h2;unfold cWt6;rw [hcls_o c h1 h2]
    have hsum_split : ∀ g : ↑L3→ Fin 6,
        score g=cWt6 g a ^ 2+cWt6 g b ^ 2 +
          ∑ c∈(Finset.univ.erase a).erase b,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)];ring
    have hrest : ∑ c∈(Finset.univ.erase a).erase b,cWt6 f' c ^ 2 =
        ∑ c∈(Finset.univ.erase a).erase b,cWt6 f c ^ 2:=by
      refine sum_congr rfl fun c hc=>?_
      rw [hwo' c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    have hposA : 1≤ A.1.card:=hpos A.1 A.2
    have hgt : score f < score f':=by
      rw [hsum_split f,hsum_split f',hrest,hwb']
      have hsq : cWt6 f a ^ 2+cWt6 f b ^ 2 < cWt6 f' a ^ 2+(cWt6 f b+A.1.card) ^ 2:=by
        nlinarith
      omega
    have:=hfmax f' hf'prop (fun c=>by obtain ⟨B,hB⟩:=card_pos.mp (by have:=hf'surj c;omega : 0 < cSz6 f' c);exact ⟨B,(mem_filter.mp hB).2⟩)
    dsimp only [score] at hgt;omega
  ·
    intro a b d hab hda hdb ha1 hd2 A hAa C hCd hlt
    by_contra hno;push Not at hno
    have hAC : A≠C:=by intro h;subst h;exact hda (hCd.symm.trans hAa)
    have hclsA_eq : (Finset.univ.filter fun X : ↑L3=>f X=a)={A}:=hsing a A ha1 hAa
    have hwa_eq : cWt6 f a=A.1.card:=by unfold cWt6;rw [hclsA_eq,sum_singleton]
    let f' : ↑L3→ Fin 6:=fun X=>if X=A then b else if X=C then a else f X
    have hf'prop : ∀ X Y : ↑L3,X≠Y→ (X.1∩Y.1).Nonempty→ f' X≠f' Y:=by
      intro X Y hXY hint;dsimp only [f']
      have honlyA : ∀ Z : ↑L3,f Z=a→ Z=A:=fun Z hZa =>
        mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hZa⟩)
      by_cases hXA : X=A <;> by_cases hYA : Y=A
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [if_pos hXA,if_neg hYA];subst hXA
        by_cases hYC : Y=C
        · rw [if_pos hYC];exact hab.symm
        · rw [if_neg hYC];intro hYb;exact hint.ne_empty (hno Y hYb.symm)
      · rw [if_neg hXA,if_pos hYA];subst hYA
        by_cases hXC : X=C
        · rw [if_pos hXC];exact hab
        · rw [if_neg hXC];intro hXb;exact hint.ne_empty (by rw [inter_comm];exact hno X hXb)
      · rw [if_neg hXA,if_neg hYA]
        by_cases hXC : X=C <;> by_cases hYC : Y=C
        · exact absurd (hXC.trans hYC.symm) hXY
        · rw [if_pos hXC,if_neg hYC];intro hYa;exact hYA (honlyA Y hYa.symm)
        · rw [if_neg hXC,if_pos hYC];intro hXa;exact hXA (honlyA X hXa)
        · rw [if_neg hXC,if_neg hYC];exact hfprop X Y hXY hint
    have hcls_a' : (Finset.univ.filter fun X : ↑L3=>f' X=a)={C}:=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_singleton]
      by_cases hXA : X=A
      · subst hXA;simp [hab.symm,hAC]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · simp [hXC]
        · rw [if_neg hXC];simp only [hXC,iff_false]
          intro hXa
          exact hXA (mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hXa⟩))
    have hcls_b' : (Finset.univ.filter fun X : ↑L3=>f' X=b) =
        insert A (Finset.univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hXA,hab,hCd,hdb]
        · rw [if_neg hXC];simp [hXA]
    have hnotA_b : A∉(Finset.univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_d' : (Finset.univ.filter fun X : ↑L3=>f X=d) =
        insert C (Finset.univ.filter fun X : ↑L3=>f' X=d):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp [hAC,hAa,hda.symm,hdb.symm]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hCd]
        · rw [if_neg hXC];simp [hXC]
    have hnotC_d : C∉(Finset.univ.filter fun X : ↑L3=>f' X=d):=by
      simp [f',hAC.symm,hda.symm]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b→ c≠d →
        (Finset.univ.filter fun X : ↑L3=>f' X=c) =
        (Finset.univ.filter fun X : ↑L3=>f X=c):=by
      intro c h1 h2 h3;ext X;simp only [f',mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp [h2.symm,hAa,h1.symm]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [h1.symm,hCd,h3.symm]
        · rw [if_neg hXC]
    have hf'surj : ∀ c : Fin 6,1≤ cSz6 f' c:=by
      intro c;unfold cSz6
      by_cases hca : c=a
      · subst hca;rw [hcls_a',card_singleton]
      · by_cases hcb : c=b
        · subst hcb;rw [hcls_b',card_insert_of_notMem hnotA_b];omega
        · by_cases hcd : c=d
          · subst hcd;have hc:=congrArg Finset.card hcls_d'
            rw [card_insert_of_notMem hnotC_d] at hc;unfold cSz6 at hd2;omega
          · rw [hcls_o c hca hcb hcd];exact hfsurj c
    have hwa' : cWt6 f' a=C.1.card:=by unfold cWt6;rw [hcls_a',sum_singleton]
    have hwb' : cWt6 f' b=cWt6 f b+A.1.card:=by
      unfold cWt6;rw [hcls_b',sum_insert hnotA_b];omega
    have hwd' : cWt6 f' d+C.1.card=cWt6 f d:=by
      unfold cWt6;rw [hcls_d',sum_insert hnotC_d];omega
    have hwo' : ∀ c : Fin 6,c≠a→ c≠b→ c≠d→ cWt6 f' c=cWt6 f c:=by
      intro c h1 h2 h3;unfold cWt6;rw [hcls_o c h1 h2 h3]
    have hsum_split : ∀ g : ↑L3→ Fin 6,
        score g=cWt6 g a ^ 2+cWt6 g b ^ 2+cWt6 g d ^ 2 +
          ∑ c∈((Finset.univ.erase a).erase b).erase d,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hdb,mem_erase.mpr ⟨hda,mem_univ d⟩⟩)]
      ring
    have hrest : ∑ c∈((Finset.univ.erase a).erase b).erase d,cWt6 f' c ^ 2 =
        ∑ c∈((Finset.univ.erase a).erase b).erase d,cWt6 f c ^ 2:=by
      refine sum_congr rfl fun c hc=>?_
      have hcd:=(mem_erase.mp hc).1
      have hcb:=(mem_erase.mp (mem_erase.mp hc).2).1
      have hca:=(mem_erase.mp (mem_erase.mp (mem_erase.mp hc).2).2).1
      rw [hwo' c hca hcb hcd]
    have hgt : score f < score f':=by
      rw [hsum_split f,hsum_split f',hrest,hwa_eq,hwa',hwb']
      have hwd_sub : cWt6 f d - C.1.card=cWt6 f' d:=by omega
      rw [hwd_sub] at hlt
      have hsq : A.1.card ^ 2+cWt6 f b ^ 2+cWt6 f d ^ 2 <
          C.1.card ^ 2+(cWt6 f b+A.1.card) ^ 2+cWt6 f' d ^ 2:=by
        nlinarith
      omega
    have:=hfmax f' hf'prop (fun c=>by obtain ⟨B,hB⟩:=card_pos.mp (by have:=hf'surj c;omega : 0 < cSz6 f' c);exact ⟨B,(mem_filter.mp hB).2⟩)
    dsimp only [score] at hgt;omega
  ·
    intro a b hab ha1 hb2 A hAa hA4 C hCb hC3 hwb3
    by_contra hno;push Not at hno
    have hAC : A≠C:=by intro h;subst h;exact hab (hAa.symm.trans hCb)
    have hclsA_eq : (Finset.univ.filter fun X : ↑L3=>f X=a)={A}:=hsing a A ha1 hAa
    have hwa_eq : cWt6 f a=4:=by unfold cWt6;rw [hclsA_eq,sum_singleton,hA4]
    let f' : ↑L3→ Fin 6:=fun X=>if X=A then b else if X=C then a else f X
    have hf'prop : ∀ X Y : ↑L3,X≠Y→ (X.1∩Y.1).Nonempty→ f' X≠f' Y:=by
      intro X Y hXY hint;dsimp only [f']
      have honlyA : ∀ Z : ↑L3,f Z=a→ Z=A:=fun Z hZa =>
        mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hZa⟩)
      by_cases hXA : X=A <;> by_cases hYA : Y=A
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [if_pos hXA,if_neg hYA];subst hXA
        by_cases hYC : Y=C
        · rw [if_pos hYC];exact hab.symm
        · rw [if_neg hYC];intro hYb;exact hint.ne_empty (hno Y hYb.symm)
      · rw [if_neg hXA,if_pos hYA];subst hYA
        by_cases hXC : X=C
        · rw [if_pos hXC];exact hab
        · rw [if_neg hXC];intro hXb;exact hint.ne_empty (by rw [inter_comm];exact hno X hXb)
      · rw [if_neg hXA,if_neg hYA]
        by_cases hXC : X=C <;> by_cases hYC : Y=C
        · exact absurd (hXC.trans hYC.symm) hXY
        · rw [if_pos hXC,if_neg hYC];intro hYa;exact hYA (honlyA Y hYa.symm)
        · rw [if_neg hXC,if_pos hYC];intro hXa;exact hXA (honlyA X hXa)
        · rw [if_neg hXC,if_neg hYC];exact hfprop X Y hXY hint
    have hcls_a' : (Finset.univ.filter fun X : ↑L3=>f' X=a)={C}:=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_singleton]
      by_cases hXA : X=A
      · subst hXA;simp [hab.symm,hAC]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · simp [hXC]
        · rw [if_neg hXC];simp only [hXC,iff_false]
          intro hXa
          exact hXA (mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hXa⟩))
    have hcls_b' : insert C (Finset.univ.filter fun X : ↑L3=>f' X=b) =
        insert A (Finset.univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_insert,mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hCb]
        · rw [if_neg hXC];simp [hXA,hXC]
    have hnotC_b' : C∉(Finset.univ.filter fun X : ↑L3=>f' X=b):=by
      simp [f',hAC.symm,hab]
    have hnotA_b : A∉(Finset.univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b →
        (Finset.univ.filter fun X : ↑L3=>f' X=c) =
        (Finset.univ.filter fun X : ↑L3=>f X=c):=by
      intro c h1 h2;ext X;simp only [f',mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp [h2.symm,hAa,h1.symm]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [h1.symm,hCb,h2.symm]
        · rw [if_neg hXC]
    have hf'surj : ∀ c : Fin 6,1≤ cSz6 f' c:=by
      intro c;unfold cSz6
      by_cases hca : c=a
      · subst hca;rw [hcls_a',card_singleton]
      · by_cases hcb : c=b
        · subst hcb;have hc:=congrArg Finset.card hcls_b'
          rw [card_insert_of_notMem hnotC_b',card_insert_of_notMem hnotA_b] at hc
          unfold cSz6 at hb2;omega
        · rw [hcls_o c hca hcb];exact hfsurj c
    have hwa' : cWt6 f' a=3:=by unfold cWt6;rw [hcls_a',sum_singleton,hC3]
    have hwb' : cWt6 f' b=cWt6 f b+1:=by
      have hs:=congrArg (fun S : Finset (↑L3)=>∑ X∈S,X.1.card) hcls_b'
      rw [sum_insert hnotC_b',sum_insert hnotA_b,hC3,hA4] at hs
      unfold cWt6;omega
    have hwo' : ∀ c : Fin 6,c≠a→ c≠b→ cWt6 f' c=cWt6 f c:=by
      intro c h1 h2;unfold cWt6;rw [hcls_o c h1 h2]
    have hsum_split : ∀ g : ↑L3→ Fin 6,
        score g=cWt6 g a ^ 2+cWt6 g b ^ 2 +
          ∑ c∈(Finset.univ.erase a).erase b,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)];ring
    have hrest : ∑ c∈(Finset.univ.erase a).erase b,cWt6 f' c ^ 2 =
        ∑ c∈(Finset.univ.erase a).erase b,cWt6 f c ^ 2:=by
      refine sum_congr rfl fun c hc=>?_
      rw [hwo' c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    have hgt : score f < score f':=by
      rw [hsum_split f,hsum_split f',hrest,hwa_eq,hwa',hwb']
      have hsq : 4 ^ 2+cWt6 f b ^ 2 < 3 ^ 2+(cWt6 f b+1) ^ 2:=by nlinarith
      omega
    have:=hfmax f' hf'prop (fun c=>by obtain ⟨B,hB⟩:=card_pos.mp (by have:=hf'surj c;omega : 0 < cSz6 f' c);exact ⟨B,(mem_filter.mp hB).2⟩)
    dsimp only [score] at hgt;omega
private theorem exists_surj_wsq_max_k6 {L3 : Finset B13}
    (hge6 : 6≤ L3.card)
    (c0 : ↑L3→ Fin 6)
    (hc0 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c0 A≠c0 B) :
    ∃ f : ↑L3→ Fin 6,
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)∧
      (∀ c : Fin 6,1≤ cSz6 f c)∧
      (∀ g : ↑L3→ Fin 6,(∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ g A≠g B) →
        (∀ c : Fin 6,∃ B : ↑L3,g B=c) →
        ∑ c : Fin 6,cWt6 g c ^ 2≤ ∑ c : Fin 6,cWt6 f c ^ 2):=by
  obtain ⟨f0,hf0,hsurj0⟩:=exists_surj_k6_of_k6 hge6 c0 hc0
  let Valid : Finset (↑L3→ Fin 6) :=
    Finset.univ.filter fun g =>
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ g A≠g B)∧
      (∀ c : Fin 6,1≤ cSz6 g c)
  have hVne : Valid.Nonempty:=⟨f0,mem_filter.mpr ⟨mem_univ _,hf0,hsurj0⟩⟩
  let score (g : ↑L3→ Fin 6) : ℕ:=∑ c : Fin 6,cWt6 g c ^ 2
  obtain ⟨f,hfV,hfmax⟩:=Finset.exists_max_image Valid score hVne
  obtain ⟨hfprop,hfsurj⟩:=(mem_filter.mp hfV).2
  refine ⟨f,hfprop,hfsurj,fun g hg hgs=>?_⟩
  have hgs1 : ∀ c : Fin 6,1≤ cSz6 g c:=fun c=>by
    obtain ⟨B,hB⟩:=hgs c;exact card_pos.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
  exact hfmax g (mem_filter.mpr ⟨mem_univ _,hg,hgs1⟩)
private lemma mL3i {L L3 : Finset B13} (h : L3=L.filter fun b=>3≤ b.card) {b : B13} :
    b∈L3↔ b∈L∧3≤ b.card:=by rw [h,mem_filter]
private def k6R2 (cb2 : ℕ) : ℕ:=if Nat.beq cb2 99 then 5 else cb2
private def k6N4 (cb1 cb2 c : ℕ) : ℕ :=
  (if Nat.beq c cb1 then 1 else 0)+(if Nat.beq c (k6R2 cb2) then 1 else 0)
private theorem k6_surj_canonical_order {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hL3_le13 : L3.card≤ 13)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hsurj : ∀ c : Fin 6,1≤ cSz6 c3 c) :
    ∃ (c6 : Fin 6→ Fin 6) (b₁' b₂' : B13) (cb1 cb2 : ℕ)
      (_hcb1 : cb1 < 5) (_hcb2 : cb2=99∨(cb2 < 5∧cb1≤ cb2)),
      Function.Injective c6∧
      ((b₁'=b₁∧b₂'=b₂)∨(b₁'=b₂∧b₂'=b₁))∧
      (∀ i : Fin 5,cSz6 c3 (c6 5) < cSz6 c3 (c6 ⟨i.1,by omega⟩)∨
        (cSz6 c3 (c6 5)=cSz6 c3 (c6 ⟨i.1,by omega⟩)∧cWt6 c3 (c6 5)≤ cWt6 c3 (c6 ⟨i.1,by omega⟩)))∧
      (∀ i j : Fin 5,i.1 < j.1 →
        cWt6 c3 (c6 ⟨j.1,by omega⟩) < cWt6 c3 (c6 ⟨i.1,by omega⟩)∨
        (cWt6 c3 (c6 ⟨j.1,by omega⟩)=cWt6 c3 (c6 ⟨i.1,by omega⟩)∧
         cSz6 c3 (c6 ⟨j.1,by omega⟩)≤ cSz6 c3 (c6 ⟨i.1,by omega⟩)))∧
      (∃ h1 : b₁'∈L3,c3 ⟨b₁',h1⟩=c6 ⟨cb1,by omega⟩)∧
      (∃ h2 : b₂'∈L3,c3 ⟨b₂',h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩)∧
      (∀ i : Fin 6,cWt6 c3 (c6 i)=3*cSz6 c3 (c6 i)+k6N4 cb1 cb2 i.1):=by
  have hkey_le : ∀ a b : Fin 6,
      100*cSz6 c3 a+cWt6 c3 a≤ 100*cSz6 c3 b+cWt6 c3 b →
      cWt6 c3 a≤ 52→ cWt6 c3 b≤ 52 →
      cSz6 c3 a < cSz6 c3 b∨(cSz6 c3 a=cSz6 c3 b∧cWt6 c3 a≤ cWt6 c3 b):=fun a b hle ha hb=>by
    omega
  have hwt_sum : ∑ c : Fin 6,cWt6 c3 c=3*L3.card+2:=by
    have h1 : ∑ c : Fin 6,cWt6 c3 c=∑ B : ↑L3,B.1.card :=
      (Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ : Finset (↑L3))) (t:=Finset.univ)
        (g:=c3) (f:=fun B : ↑L3=>B.1.card) (fun _ _=>mem_univ _))
    rw [h1,sum_coe_sort L3]
    have hb₁3 : b₁∈L3:=(mL3i hL3_def).mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=(mL3i hL3_def).mpr ⟨hb₂L,by omega⟩
    have hsplit:=sum_congr rfl fun b (hb : b∈L3) =>
      show b.card=3+(if b=b₁ then 1 else 0)+(if b=b₂ then 1 else 0) by
        have hbm:=(mL3i hL3_def).mp hb
        by_cases h1' : b=b₁
        · subst h1';simp [hb₁4,hne12]
        · by_cases h2' : b=b₂
          · subst h2';simp [hb₂4,Ne.symm hne12]
          · have:=hrest3 b hbm.1 h1' h2';simp [h1',h2'];omega
    rw [hsplit,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hb₁3,
        sum_ite_eq',if_pos hb₂3];omega
  have hwt_le52 : ∀ c : Fin 6,cWt6 c3 c≤ 52:=fun c=>by
    have hle : cWt6 c3 c≤ ∑ c' : Fin 6,cWt6 c3 c':=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ c)
    omega
  obtain ⟨cl,_,hcl_min⟩:=Finset.exists_min_image (Finset.univ : Finset (Fin 6))
    (fun c=>100*cSz6 c3 c+cWt6 c3 c) ⟨0,mem_univ 0⟩
  let rest : Finset (Fin 6):=Finset.univ.erase cl
  have hrest_card : rest.card=5:=by rw [card_erase_of_mem (mem_univ cl),card_univ,Fintype.card_fin]
  let key2 (c : Fin 6) : ℕ:=100*cWt6 c3 c+cSz6 c3 c
  obtain ⟨r0,hr0m,hr0max⟩:=Finset.exists_max_image rest key2 (card_pos.mp (by omega))
  let s1:=rest.erase r0
  have hs1c : s1.card=4:=by rw [card_erase_of_mem hr0m,hrest_card]
  obtain ⟨r1,hr1m,hr1max⟩:=Finset.exists_max_image s1 key2 (card_pos.mp (by omega))
  let s2:=s1.erase r1
  have hs2c : s2.card=3:=by rw [card_erase_of_mem hr1m,hs1c]
  obtain ⟨r2,hr2m,hr2max⟩:=Finset.exists_max_image s2 key2 (card_pos.mp (by omega))
  let s3:=s2.erase r2
  have hs3c : s3.card=2:=by rw [card_erase_of_mem hr2m,hs2c]
  obtain ⟨r3,hr3m,hr3max⟩:=Finset.exists_max_image s3 key2 (card_pos.mp (by omega))
  let s4:=s3.erase r3
  have hs4c : s4.card=1:=by rw [card_erase_of_mem hr3m,hs3c]
  obtain ⟨r4,hr4m⟩:=card_pos.mp (by omega : 0 < s4.card)
  let c6 : Fin 6→ Fin 6:=fun i =>
    match i.1 with | 0=>r0 | 1=>r1 | 2=>r2 | 3=>r3 | 4=>r4 | _=>cl
  have hne0l : r0≠cl:=(mem_erase.mp hr0m).1
  have hne10 : r1≠r0:=(mem_erase.mp hr1m).1
  have hne1l : r1≠cl:=(mem_erase.mp (mem_erase.mp hr1m).2).1
  have hne21 : r2≠r1:=(mem_erase.mp hr2m).1
  have hne20 : r2≠r0:=(mem_erase.mp (mem_erase.mp hr2m).2).1
  have hne2l : r2≠cl:=(mem_erase.mp (mem_erase.mp (mem_erase.mp hr2m).2).2).1
  have hne32 : r3≠r2:=(mem_erase.mp hr3m).1
  have hne31 : r3≠r1:=(mem_erase.mp (mem_erase.mp hr3m).2).1
  have hne30 : r3≠r0:=(mem_erase.mp (mem_erase.mp (mem_erase.mp hr3m).2).2).1
  have hne3l : r3≠cl:=(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hr3m).2).2).2).1
  have hne43 : r4≠r3:=(mem_erase.mp hr4m).1
  have hne42 : r4≠r2:=(mem_erase.mp (mem_erase.mp hr4m).2).1
  have hne41 : r4≠r1:=(mem_erase.mp (mem_erase.mp (mem_erase.mp hr4m).2).2).1
  have hne40 : r4≠r0:=(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hr4m).2).2).2).1
  have hne4l : r4≠cl:=(mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hr4m).2).2).2).2).1
  have hc6_inj : Function.Injective c6:=by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [c6] at hab <;> first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hkey2_desc : ∀ i j : Fin 5,i.1 < j.1→ key2 (c6 ⟨j.1,by omega⟩)≤ key2 (c6 ⟨i.1,by omega⟩):=by
    intro i j hij
    have h1 : key2 r1≤ key2 r0:=hr0max r1 (mem_erase.mp hr1m).2
    have h2 : key2 r2≤ key2 r1:=hr1max r2 (mem_erase.mp hr2m).2
    have h3 : key2 r3≤ key2 r2:=hr2max r3 (mem_erase.mp hr3m).2
    have h4 : key2 r4≤ key2 r3:=hr3max r4 (mem_erase.mp hr4m).2
    fin_cases i <;> fin_cases j <;> simp only [c6] at hij ⊢ <;> omega
  have hsz_le13 : ∀ c : Fin 6,cSz6 c3 c≤ 13:=fun c=>by
    have h1 : cSz6 c3 c≤ L3.card:=by
      unfold cSz6;exact (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_coe])
    omega
  have hdesc : ∀ i j : Fin 5,i.1 < j.1 →
      cWt6 c3 (c6 ⟨j.1,by omega⟩) < cWt6 c3 (c6 ⟨i.1,by omega⟩)∨
      (cWt6 c3 (c6 ⟨j.1,by omega⟩)=cWt6 c3 (c6 ⟨i.1,by omega⟩)∧
       cSz6 c3 (c6 ⟨j.1,by omega⟩)≤ cSz6 c3 (c6 ⟨i.1,by omega⟩)):=fun i j hij=>by
    have hk:=hkey2_desc i j hij;dsimp only [key2] at hk
    have ha:=hsz_le13 (c6 ⟨j.1,by omega⟩);have hb:=hsz_le13 (c6 ⟨i.1,by omega⟩);omega
  have hmin5 : ∀ i : Fin 5,cSz6 c3 (c6 5) < cSz6 c3 (c6 ⟨i.1,by omega⟩)∨
      (cSz6 c3 (c6 5)=cSz6 c3 (c6 ⟨i.1,by omega⟩)∧cWt6 c3 (c6 5)≤ cWt6 c3 (c6 ⟨i.1,by omega⟩)):=fun i =>
    hkey_le (c6 5) (c6 ⟨i.1,by omega⟩) (hcl_min _ (mem_univ _)) (hwt_le52 _) (hwt_le52 _)
  have hb₁3 : b₁∈L3:=(mL3i hL3_def).mpr ⟨hb₁L,by omega⟩
  have hb₂3 : b₂∈L3:=(mL3i hL3_def).mpr ⟨hb₂L,by omega⟩
  obtain ⟨k1,hk1⟩:=hc6_bij.2 (c3 ⟨b₁,hb₁3⟩)
  obtain ⟨k2,hk2⟩:=hc6_bij.2 (c3 ⟨b₂,hb₂3⟩)
  have hnot_both5 : ¬ (k1=5∧k2=5):=by
    rintro ⟨rfl,rfl⟩
    have hsub : ({⟨b₁,hb₁3⟩,⟨b₂,hb₂3⟩} : Finset (↑L3))⊆Finset.univ.filter fun B : ↑L3=>c3 B=cl:=by
      intro B hB;rcases mem_insert.mp hB with rfl | hB'
      · exact mem_filter.mpr ⟨mem_univ _,hk1.symm⟩
      · rw [mem_singleton.mp hB'];exact mem_filter.mpr ⟨mem_univ _,hk2.symm⟩
    have hne_sub : (⟨b₁,hb₁3⟩ : ↑L3)≠⟨b₂,hb₂3⟩:=fun h=>hne12 (congrArg Subtype.val h)
    have hszcl : 2≤ cSz6 c3 cl:=by
      calc 2=({⟨b₁,hb₁3⟩,⟨b₂,hb₂3⟩} : Finset (↑L3)).card:=(card_pair hne_sub).symm
        _≤ _:=card_le_card hsub
    have hwtcl : 8≤ cWt6 c3 cl:=by
      calc 8=∑ B∈({⟨b₁,hb₁3⟩,⟨b₂,hb₂3⟩} : Finset (↑L3)),B.1.card:=by
            rw [sum_pair hne_sub,hb₁4,hb₂4]
        _≤ cWt6 c3 cl:=sum_le_sum_of_subset hsub
    have hall_ge8 : ∀ c : Fin 6,8≤ cWt6 c3 c:=fun c=>by
      have hm:=hcl_min c (mem_univ c)
      have h52:=hwt_le52 c;have h52l:=hwt_le52 cl
      have hge:=hkey_le cl c hm h52l h52
      rcases hge with hlt | ⟨heq,hw⟩
      ·
        have h3 : 3*cSz6 c3 c≤ cWt6 c3 c:=by
          unfold cWt6 cSz6
          calc 3*(Finset.univ.filter fun B : ↑L3=>c3 B=c).card
              = ∑ _B∈Finset.univ.filter (fun B : ↑L3=>c3 B=c),3:=by rw [sum_const,smul_eq_mul,mul_comm]
            _≤ _:=sum_le_sum fun B _=>((mL3i hL3_def).mp B.2).2
        omega
      · omega
    have hsum48 : 48≤ ∑ c : Fin 6,cWt6 c3 c:=by
      calc 48=∑ _c : Fin 6,8:=by decide
        _≤ _:=sum_le_sum fun c _=>hall_ge8 c
    omega
  have hwt_formula : ∀ (b₁' b₂' : B13) (cb1 cb2 : ℕ) (hcb1 : cb1 < 5) (hcb2v : cb2=99∨cb2 < 5),
      ((b₁'=b₁∧b₂'=b₂)∨(b₁'=b₂∧b₂'=b₁)) →
      ∀ (h1 : b₁'∈L3) (h2 : b₂'∈L3),
      c3 ⟨b₁',h1⟩=c6 ⟨cb1,by omega⟩ →
      c3 ⟨b₂',h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩ →
      ∀ i : Fin 6,cWt6 c3 (c6 i)=3*cSz6 c3 (c6 i)+k6N4 cb1 cb2 i.1:=by
    intro b₁' b₂' cb1 cb2 hcb1 hcb2v hswap h1 h2 hc1 hc2 i
    have hne' : b₁'≠b₂':=by rcases hswap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hne12;exact hne12.symm
    have h41' : b₁'.card=4:=by rcases hswap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hb₁4;exact hb₂4
    have h42' : b₂'.card=4:=by rcases hswap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact hb₂4;exact hb₁4
    have hrest' : ∀ b∈L,b≠b₁'→ b≠b₂'→ b.card≤ 3:=by
      intro b hb h1' h2';rcases hswap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hrest3 b hb h1' h2'
      · exact hrest3 b hb h2' h1'
    let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c6 i
    have hsum : cWt6 c3 (c6 i)=∑ B∈cls,(3+(if B=⟨b₁',h1⟩ then 1 else 0)+(if B=⟨b₂',h2⟩ then 1 else 0)):=by
      unfold cWt6;refine sum_congr rfl fun B _=>?_
      have hBL:=(mL3i hL3_def).mp B.2
      by_cases hB1 : B=⟨b₁',h1⟩
      · subst hB1;simp [h41',Subtype.ext_iff,hne']
      · by_cases hB2 : B=⟨b₂',h2⟩
        · subst hB2;simp [h42',Subtype.ext_iff,Ne.symm hne']
        · have:=hrest' B.1 hBL.1 (fun h=>hB1 (Subtype.ext h)) (fun h=>hB2 (Subtype.ext h))
          simp [hB1,hB2];omega
    rw [hsum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',sum_ite_eq']
    have hm1 : (⟨b₁',h1⟩ : ↑L3)∈cls↔ i.1=cb1:=by
      simp only [cls,mem_filter,mem_univ,true_and,hc1]
      exact ⟨fun h=>(congrArg Fin.val (hc6_inj h)).symm,fun h=>congrArg c6 (Fin.ext h.symm)⟩
    have hm2 : (⟨b₂',h2⟩ : ↑L3)∈cls↔ i.1=k6R2 cb2:=by
      simp only [cls,mem_filter,mem_univ,true_and,hc2]
      exact ⟨fun h=>(congrArg Fin.val (hc6_inj h)).symm,fun h=>congrArg c6 (Fin.ext h.symm)⟩
    unfold cSz6 k6N4
    dsimp only [cls] at *
    by_cases e1 : i.1=cb1 <;> by_cases e2 : i.1=k6R2 cb2
    · rw [if_pos (hm1.mpr e1),if_pos (hm2.mpr e2)];simp only [Nat.beq_eq];split_ifs <;> omega
    · rw [if_pos (hm1.mpr e1),if_neg (fun h=>e2 (hm2.mp h))];simp only [Nat.beq_eq];split_ifs <;> omega
    · rw [if_neg (fun h=>e1 (hm1.mp h)),if_pos (hm2.mpr e2)];simp only [Nat.beq_eq];split_ifs <;> omega
    · rw [if_neg (fun h=>e1 (hm1.mp h)),if_neg (fun h=>e2 (hm2.mp h))];simp only [Nat.beq_eq];split_ifs <;> omega
  by_cases hk2_5 : k2=5
  · have hk1_lt : k1.1 < 5:=by have:=k1.2;by_contra hge;exact hnot_both5 ⟨Fin.ext (by omega),hk2_5⟩
    have h1e : c3 ⟨b₁,hb₁3⟩=c6 ⟨k1.1,by omega⟩:=hk1.symm
    have h2e : c3 ⟨b₂,hb₂3⟩=c6 ⟨k6R2 99,by decide⟩:=hk2.symm.trans (congrArg c6 hk2_5)
    exact ⟨c6,b₁,b₂,k1.1,99,hk1_lt,Or.inl rfl,hc6_inj,Or.inl ⟨rfl,rfl⟩,hmin5,hdesc,
      ⟨hb₁3,h1e⟩,⟨hb₂3,h2e⟩,hwt_formula b₁ b₂ k1.1 99 hk1_lt (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩) hb₁3 hb₂3 h1e h2e⟩
  · by_cases hk1_5 : k1=5
    · have hk2_lt : k2.1 < 5:=by have:=k2.2;by_contra hge;exact hk2_5 (Fin.ext (by omega))
      have h1e : c3 ⟨b₂,hb₂3⟩=c6 ⟨k2.1,by omega⟩:=hk2.symm
      have h2e : c3 ⟨b₁,hb₁3⟩=c6 ⟨k6R2 99,by decide⟩:=hk1.symm.trans (congrArg c6 hk1_5)
      exact ⟨c6,b₂,b₁,k2.1,99,hk2_lt,Or.inl rfl,hc6_inj,Or.inr ⟨rfl,rfl⟩,hmin5,hdesc,
        ⟨hb₂3,h1e⟩,⟨hb₁3,h2e⟩,hwt_formula b₂ b₁ k2.1 99 hk2_lt (Or.inl rfl) (Or.inr ⟨rfl,rfl⟩) hb₂3 hb₁3 h1e h2e⟩
    · have hk1_lt : k1.1 < 5:=by have:=k1.2;by_contra hge;exact hk1_5 (Fin.ext (by omega))
      have hk2_lt : k2.1 < 5:=by have:=k2.2;by_contra hge;exact hk2_5 (Fin.ext (by omega))
      by_cases hle : k1.1≤ k2.1
      · have h1e : c3 ⟨b₁,hb₁3⟩=c6 ⟨k1.1,by omega⟩:=hk1.symm
        have h2e : c3 ⟨b₂,hb₂3⟩=c6 ⟨k6R2 k2.1,by unfold k6R2;simp [show k2.1≠99 by omega]⟩:=by
          have : (⟨k6R2 k2.1,by unfold k6R2;simp [show k2.1≠99 by omega]⟩ : Fin 6)=k2:=by
            apply Fin.ext;unfold k6R2;simp [show k2.1≠99 by omega]
          rw [this];exact hk2.symm
        exact ⟨c6,b₁,b₂,k1.1,k2.1,hk1_lt,Or.inr ⟨hk2_lt,hle⟩,hc6_inj,Or.inl ⟨rfl,rfl⟩,hmin5,hdesc,
          ⟨hb₁3,h1e⟩,⟨hb₂3,h2e⟩,hwt_formula b₁ b₂ k1.1 k2.1 hk1_lt (Or.inr hk2_lt) (Or.inl ⟨rfl,rfl⟩) hb₁3 hb₂3 h1e h2e⟩
      · have h1e : c3 ⟨b₂,hb₂3⟩=c6 ⟨k2.1,by omega⟩:=hk2.symm
        have h2e : c3 ⟨b₁,hb₁3⟩=c6 ⟨k6R2 k1.1,by unfold k6R2;simp [show k1.1≠99 by omega]⟩:=by
          have : (⟨k6R2 k1.1,by unfold k6R2;simp [show k1.1≠99 by omega]⟩ : Fin 6)=k1:=by
            apply Fin.ext;unfold k6R2;simp [show k1.1≠99 by omega]
          rw [this];exact hk1.symm
        exact ⟨c6,b₂,b₁,k2.1,k1.1,hk2_lt,Or.inr ⟨hk1_lt,by omega⟩,hc6_inj,Or.inr ⟨rfl,rfl⟩,hmin5,hdesc,
          ⟨hb₂3,h1e⟩,⟨hb₁3,h2e⟩,hwt_formula b₂ b₁ k2.1 k1.1 hk2_lt (Or.inr hk1_lt) (Or.inr ⟨rfl,rfl⟩) hb₂3 hb₁3 h1e h2e⟩
private def pairsOf : List ℕ→ List (ℕ × ℕ)
  | r :: v :: rest=>(r,v) :: pairsOf rest
  | _=>[]
private abbrev p:=pairsOf
end K6Eng


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset K6Eng
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∃ c3 : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c : Fin 6, 1 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card) ∧
    (∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2) ∧
    (∀ c : Fin 6, 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card →
      ∀ A : ↑L3, c3 A ≠ c → ∃ B : ↑L3, c3 B = c ∧ (A.1 ∩ B.1).Nonempty)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
let wc (i : Fin 6) := 3 * sc i + (if i = cb1 then 1 else 0) + (if i = cb2 then 1 else 0);
9 ≤ #L3 ∧ #L3 ≤ 11 ∧ 3 ≤ sc 0 ∧ (∀ i : Fin 5, sc ⟨i.1 + 1, by omega⟩ ≤ sc ⟨i.1, by omega⟩) ∧
(∀ i : Fin 5, wc ⟨i.1 + 1, by omega⟩ ≤ wc ⟨i.1, by omega⟩) ∧
cb1.1 < 5 ∧ cb1.1 ≤ cb2.1 ∧ (cb1 = cb2 → 2 ≤ sc cb1) ∧ wc 0 ≤ 13 → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
let wc (i : Fin 6) := 3 * sc i + (if i = cb1 then 1 else 0) + (if i = cb2 then 1 else 0);
#L3 = 12 ∧ 3 ≤ sc 0 ∧ (∀ i : Fin 5, sc ⟨i.1 + 1, by omega⟩ ≤ sc ⟨i.1, by omega⟩) ∧
(∀ i : Fin 5, wc ⟨i.1 + 1, by omega⟩ ≤ wc ⟨i.1, by omega⟩) ∧
cb1.1 < 5 ∧ cb1.1 ≤ cb2.1 ∧ (cb1 = cb2 → 2 ≤ sc cb1) ∧ wc 0 ≤ 13 → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6), Function.Injective c6 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 6, ∃ B : ↑L3, c3 B = c) →
(∀ f : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c, ∃ B, f B = c) →
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => f B = c, #B.1) ^ 2 ≤
  ∑ c : Fin 6, (∑ B ∈ univ.filter fun B => c3 B = c, #B.1) ^ 2) →
∀ (cb1 cb2 : Fin 6), (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2) →
let sc (i : Fin 6) := #(univ.filter fun B : ↑L3 => c3 B = c6 i);
let wc (i : Fin 6) := 3 * sc i + (if i = cb1 then 1 else 0) + (if i = cb2 then 1 else 0);
#L3 = 13 ∧ 3 ≤ sc 0 ∧ (∀ i : Fin 5, sc ⟨i.1 + 1, by omega⟩ ≤ sc ⟨i.1, by omega⟩) ∧
(∀ i : Fin 5, wc ⟨i.1 + 1, by omega⟩ ≤ wc ⟨i.1, by omega⟩) ∧
cb1.1 < 5 ∧ cb1.1 ≤ cb2.1 ∧ (cb1 = cb2 → 2 ≤ sc cb1) ∧ wc 0 ≤ 13 → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hleD hc6
  have hd3_5 := hleD
  obtain ⟨c0, hc0, _, _⟩ := hc6
  have hpos : ∀ B ∈ L3, 1 ≤ B.card := fun B hB => by
    have := (mem_filter.mp hB).2; omega
  obtain ⟨c3, hc3, hsurj, hwsq⟩ := exists_surj_wsq_max_k6 (by omega : 6 ≤ L3.card) c0 hc0
  obtain ⟨hhit1, hhit2, hhit3⟩ := k6_hits_of_wsq_max hpos c3 hc3 hsurj hwsq
  by_cases hmax2 : ∀ c : Fin 6, cSz6 c3 c ≤ 2
  · have hb34 : ∀ B ∈ L3, 3 ≤ B.card ∧ B.card ≤ 4 := fun B hB => by
      rcases hex4 with ⟨b₁, _, b₂, _, _, hb₁4, hb₂4, hrest3⟩
      have hB' := mem_filter.mp hB
      refine ⟨hB'.2, ?_⟩
      by_cases h1' : B = b₁; exact h1' ▸ hb₁4.le
      by_cases h2' : B = b₂; exact h2' ▸ hb₂4.le
      exact (hrest3 B hB'.1 h1' h2').trans (by decide)
    have hHit2' := k6_max2_of_surj_max_wsq hge9 hb34 c3 hsurj hmax2 hhit1 hhit2
    have hcard_eq : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card = cSz6 c3 c := fun c => by
      unfold cSz6
      refine Finset.card_bij (fun b hb => ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_
      · intro b hb; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.choose_spec⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro B hB; exact ⟨B.1, mem_filter.mpr ⟨B.2, ⟨B.2, (mem_filter.mp hB).2⟩⟩, Subtype.eta B B.2⟩
    exact h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hd3_5
      ⟨c3, hc3, fun c => by rw [hcard_eq c]; exact hsurj c, fun c => by rw [hcard_eq c]; exact hmax2 c,
       fun c hc => hHit2' c (by rw [← hcard_eq c]; exact hc)⟩
  · push Not at hmax2
    obtain ⟨cMax, hcMax3⟩ := hmax2
    rcases hex4 with ⟨b₁, hb₁L, b₂, hb₂L, hne12, hb₁4, hb₂4, hrest3⟩
    obtain ⟨c6, b₁', b₂', cb1, cb2, hcb1_lt5, hcb2_ord, hc6_inj, hb12_sw, h5min, h04desc, hb₁c, hb₂c, hwt_eq⟩ :=
      k6_surj_canonical_order rfl hle13 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 hsurj
    have hb₁'L : b₁' ∈ L := by rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb₂'L : b₂' ∈ L := by rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hne12' : b₁' ≠ b₂' := by rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne12; exact hne12.symm
    have hb₁'4 : b₁'.card = 4 := by rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb₂'4 : b₂'.card = 4 := by rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hrest3' : ∀ b ∈ L, b ≠ b₁' → b ≠ b₂' → b.card ≤ 3 := fun b hb h1' h2' => by
      rcases hb12_sw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrest3 b hb h1' h2'
      · exact hrest3 b hb h2' h1'
    have hsurj_ex : ∀ c : Fin 6, ∃ B : ↑L3, c3 B = c := fun c => by
      obtain ⟨B, hB⟩ := card_pos.mp (by have := hsurj c; omega : 0 < cSz6 c3 c)
      exact ⟨B, (mem_filter.mp hB).2⟩
    let cb1F : Fin 6 := ⟨cb1, by omega⟩
    let cb2F : Fin 6 := ⟨k6R2 cb2, by unfold k6R2; simp only [Nat.beq_eq]; split_ifs <;> omega⟩
    have hcb1_col : ∀ h : b₁' ∈ L3, c3 ⟨b₁', h⟩ = c6 cb1F := fun h => by
      obtain ⟨_, hc⟩ := hb₁c; exact hc
    have hcb2_col : ∀ h : b₂' ∈ L3, c3 ⟨b₂', h⟩ = c6 cb2F := fun h => by
      obtain ⟨_, hc⟩ := hb₂c; exact hc
    have hwc_eq : ∀ i : Fin 6, cWt6 c3 (c6 i) =
        3 * cSz6 c3 (c6 i) + (if i = cb1F then 1 else 0) + (if i = cb2F then 1 else 0) := fun i => by
      rw [hwt_eq i]; unfold k6N4
      have e1 : (i.1 = cb1) ↔ (i = cb1F) := by simp [Fin.ext_iff, cb1F]
      have e2 : (i.1 = k6R2 cb2) ↔ (i = cb2F) := by simp [Fin.ext_iff, cb2F]
      simp only [Nat.beq_eq, e1, e2]; ring
    have hwc_desc : ∀ i : Fin 5, cWt6 c3 (c6 ⟨i.1 + 1, by omega⟩) ≤ cWt6 c3 (c6 ⟨i.1, by omega⟩) := fun i => by
      by_cases hi4 : i.1 < 4
      · have h := h04desc ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
        dsimp only at h
        rcases h with hlt | ⟨heq, _⟩ <;> omega
      · have hi_eq : i.1 = 4 := by omega
        have h := h5min ⟨4, by omega⟩
        have heq1 : (⟨i.1 + 1, by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp; omega)
        have heq2 : (⟨i.1, by omega⟩ : Fin 6) = 4 := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
        rcases h with hlt | ⟨heq, hle⟩
        · have hlt' : cSz6 c3 (c6 5) < cSz6 c3 (c6 4) := hlt
          have w5 := hwc_eq 5; have w4 := hwc_eq 4
          have : (if (5 : Fin 6) = cb1F then 1 else 0) + (if (5 : Fin 6) = cb2F then 1 else 0) ≤ 2 := by split_ifs <;> omega
          omega
        · exact hle
    have hsc_desc : ∀ i : Fin 5, cSz6 c3 (c6 ⟨i.1 + 1, by omega⟩) ≤ cSz6 c3 (c6 ⟨i.1, by omega⟩) := fun i => by
      have hw := hwc_desc i
      have w1 := hwc_eq ⟨i.1 + 1, by omega⟩; have w2 := hwc_eq ⟨i.1, by omega⟩
      have hle2 : (if (⟨i.1, by omega⟩ : Fin 6) = cb1F then 1 else 0) + (if (⟨i.1, by omega⟩ : Fin 6) = cb2F then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      omega
    have hsc_mono : ∀ a b : Fin 6, a.1 ≤ b.1 → cSz6 c3 (c6 b) ≤ cSz6 c3 (c6 a) := fun a b hab => by
      have d0 : cSz6 c3 (c6 1) ≤ cSz6 c3 (c6 0) := hsc_desc 0
      have d1 : cSz6 c3 (c6 2) ≤ cSz6 c3 (c6 1) := hsc_desc 1
      have d2 : cSz6 c3 (c6 3) ≤ cSz6 c3 (c6 2) := hsc_desc 2
      have d3 : cSz6 c3 (c6 4) ≤ cSz6 c3 (c6 3) := hsc_desc 3
      have d4 : cSz6 c3 (c6 5) ≤ cSz6 c3 (c6 4) := hsc_desc 4
      fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;> omega
    have hsc0_ge3 : 3 ≤ cSz6 c3 (c6 0) := by
      have hbij := Finite.injective_iff_bijective.mp hc6_inj
      obtain ⟨j, hj⟩ := hbij.2 cMax
      have := hsc_mono 0 j (Nat.zero_le _); rw [hj] at this; omega
    have hcb1_le_cb2 : cb1F.1 ≤ cb2F.1 := by
      dsimp only [cb1F, cb2F, k6R2]
      rcases hcb2_ord with rfl | ⟨_, hle⟩
      · simp; omega
      · rw [if_neg (by simp [Nat.beq_eq]; omega)]; exact hle
    have hcb_eq_ge2 : cb1F = cb2F → 2 ≤ cSz6 c3 (c6 cb1F) := fun heq => by
      obtain ⟨h1', hc1'⟩ := hb₁c; obtain ⟨h2', hc2'⟩ := hb₂c
      have hne : (⟨b₁', h1'⟩ : ↑L3) ≠ ⟨b₂', h2'⟩ := fun h => hne12' (congrArg Subtype.val h)
      have hsub : ({⟨b₁', h1'⟩, ⟨b₂', h2'⟩} : Finset (↑L3)) ⊆ Finset.univ.filter fun B : ↑L3 => c3 B = c6 cb1F := by
        intro X hX; rcases mem_insert.mp hX with rfl | hX'
        · exact mem_filter.mpr ⟨mem_univ _, hc1'⟩
        · rw [mem_singleton.mp hX']; exact mem_filter.mpr ⟨mem_univ _, hc2'.trans (congrArg c6 heq.symm)⟩
      calc 2 = ({⟨b₁', h1'⟩, ⟨b₂', h2'⟩} : Finset (↑L3)).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    have hwc0_le13 : cWt6 c3 (c6 0) ≤ 13 := by
      unfold cWt6
      have hdisj : ((Finset.univ.filter fun B : ↑L3 => c3 B = c6 0) : Set (↑L3)).PairwiseDisjoint (fun B : ↑L3 => B.1) := by
        intro A hA B hB hne; rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
        by_contra hne'; exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
      rw [← card_biUnion hdisj]
      exact (card_le_card (subset_univ _)).trans (by simp)
    have hwc_desc' : ∀ i : Fin 5,
        3 * cSz6 c3 (c6 ⟨i.1 + 1, by omega⟩) + (if (⟨i.1 + 1, by omega⟩ : Fin 6) = cb1F then 1 else 0) + (if (⟨i.1 + 1, by omega⟩ : Fin 6) = cb2F then 1 else 0) ≤
        3 * cSz6 c3 (c6 ⟨i.1, by omega⟩) + (if (⟨i.1, by omega⟩ : Fin 6) = cb1F then 1 else 0) + (if (⟨i.1, by omega⟩ : Fin 6) = cb2F then 1 else 0) := fun i => by
      have := hwc_desc i; rw [hwc_eq, hwc_eq] at this; exact this
    have hwc0_le13' : 3 * cSz6 c3 (c6 0) + (if (0 : Fin 6) = cb1F then 1 else 0) + (if (0 : Fin 6) = cb2F then 1 else 0) ≤ 13 := by
      rw [← hwc_eq 0]; exact hwc0_le13
    exfalso
    by_cases h11 : L3.card ≤ 11
    · exact h2 L hsize hlin hcov hMcore hW12 hd3_5 b₁' hb₁'L b₂' hb₂'L hne12' hb₁'4 hb₂'4 hrest3'
        c3 c6 hc6_inj hc3 hsurj_ex hwsq cb1F cb2F hcb1_col hcb2_col
        ⟨hge9, h11, hsc0_ge3, hsc_desc, hwc_desc', hcb1_lt5, hcb1_le_cb2, hcb_eq_ge2, hwc0_le13'⟩
    · by_cases h12 : L3.card = 12
      · exact h3 L hsize hlin hcov hMcore hW12 hd3_5 b₁' hb₁'L b₂' hb₂'L hne12' hb₁'4 hb₂'4 hrest3'
          c3 c6 hc6_inj hc3 hsurj_ex hwsq cb1F cb2F hcb1_col hcb2_col
          ⟨h12, hsc0_ge3, hsc_desc, hwc_desc', hcb1_lt5, hcb1_le_cb2, hcb_eq_ge2, hwc0_le13'⟩
      · have h13 : L3.card = 13 := by omega
        exact h4 L hsize hlin hcov hMcore hW12 hd3_5 b₁' hb₁'L b₂' hb₂'L hne12' hb₁'4 hb₂'4 hrest3'
          c3 c6 hc6_inj hc3 hsurj_ex hwsq cb1F cb2F hcb1_col hcb2_col
          ⟨h13, hsc0_ge3, hsc_desc, hwc_desc', hcb1_lt5, hcb1_le_cb2, hcb_eq_ge2, hwc0_le13'⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
