import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TCEng
open Finset
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
private def cWt6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  ∑ B∈univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSz6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  (univ.filter (fun B : ↑L3=>f B=c)).card
private lemma exists_surj_k6_of_k6 {L3 : Finset B13} (hge6 : 6≤ L3.card)
    (c0 : ↑L3→ Fin 6)
    (hc0 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c0 A≠c0 B) :
    ∃ f : ↑L3→ Fin 6,
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)∧
      (∀ c : Fin 6,1≤ cSz6 f c):=by
  let emptyCnt (g : ↑L3→ Fin 6) : ℕ:=(univ.filter fun c : Fin 6=>cSz6 g c=0).card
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
    have hne_e : (univ.filter fun c : Fin 6=>cSz6 g c=0).Nonempty :=
      card_pos.mp (by dsimp only [emptyCnt] at hk;omega)
    obtain ⟨ce,hce_mem⟩:=hne_e
    have hce0 : cSz6 g ce=0:=(mem_filter.mp hce_mem).2
    have hsum : ∑ c : Fin 6,cSz6 g c=L3.card:=by
      have hpart:=card_eq_sum_card_fiberwise (f:=g) (s:=(univ : Finset (↑L3)))
        (t:=(univ : Finset (Fin 6))) (fun _ _=>mem_univ _)
      rw [card_univ,Fintype.card_coe] at hpart
      exact hpart.symm
    have hex_ge2 : ∃ cb : Fin 6,2≤ cSz6 g cb:=by
      by_contra hle1
      push Not at hle1
      have hsum_le : ∑ c : Fin 6,cSz6 g c≤ 5:=by
        have hs:=add_sum_erase univ (fun c : Fin 6=>cSz6 g c) (mem_univ ce)
        have hrest : ∑ c∈univ.erase ce,cSz6 g c≤ ∑ _c∈univ.erase ce,1 :=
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
      have heq : (univ.filter fun X : ↑L3=>g' X=ce)={A}:=by
        ext X;simp only [g',mem_filter,mem_univ,true_and,mem_singleton]
        by_cases hXA : X=A
        · simp [hXA]
        · simp only [hXA,iff_false]
          intro hXce
          have : 0 < cSz6 g ce:=card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,hXce⟩⟩
          omega
      change (univ.filter fun X : ↑L3=>g' X=ce).card=1
      rw [heq,card_singleton]
    have hsz_cb' : cSz6 g' cb+1=cSz6 g cb:=by
      have heq : (univ.filter fun X : ↑L3=>g X=cb) =
          insert A (univ.filter fun X : ↑L3=>g' X=cb):=by
        ext X;simp only [g',mem_filter,mem_univ,true_and,mem_insert]
        by_cases hXA : X=A
        · subst hXA;simp [hAg,hne_cb.symm]
        · simp [hXA]
      have hnot : A∉(univ.filter fun X : ↑L3=>g' X=cb):=by
        simp [g',hne_cb.symm]
      have hc:=congrArg Finset.card heq
      rw [card_insert_of_notMem hnot] at hc
      change (univ.filter fun X : ↑L3=>g' X=cb).card+1 =
        (univ.filter fun X : ↑L3=>g X=cb).card
      omega
    have hsz_oth : ∀ c : Fin 6,c≠ce→ c≠cb→ cSz6 g' c=cSz6 g c:=by
      intro c h1 h2;unfold cSz6;congr 1;ext X
      simp only [g',mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp [h1.symm,hAg,h2.symm]
      · simp [hXA]
    have hempty' : emptyCnt g'=k:=by
      have heq : (univ.filter fun c : Fin 6=>cSz6 g c=0) =
          insert ce (univ.filter fun c : Fin 6=>cSz6 g' c=0):=by
        ext c;simp only [mem_filter,mem_univ,true_and,mem_insert]
        by_cases hce : c=ce
        · subst hce;simp [hce0]
        · by_cases hcb : c=cb
          · subst hcb;simp [hne_cb];omega
          · rw [hsz_oth c hce hcb];simp [hce]
      have hnot : ce∉(univ.filter fun c : Fin 6=>cSz6 g' c=0):=by
        simp [hsz_ce']
      have hc:=congrArg Finset.card heq
      rw [card_insert_of_notMem hnot] at hc
      dsimp only [emptyCnt] at hk ⊢;omega
    exact ih g' hg' hempty'
set_option maxHeartbeats 1200000 in
private theorem k6HWM {L3 : Finset B13}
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
      (univ.filter fun X : ↑L3=>f X=a)={A}:=by
    intro a A ha1 hAa
    have hsub : {A}⊆univ.filter (fun X : ↑L3=>f X=a):=by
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
    have hcls_b : (univ.filter fun X : ↑L3=>f' X=b) =
        insert A (univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp
      · simp [hXA]
    have hnotA_b : A∉(univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_a : (univ.filter fun X : ↑L3=>f X=a) =
        insert A (univ.filter fun X : ↑L3=>f' X=a):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp [hAa,hab.symm]
      · simp [hXA]
    have hnotA_a : A∉(univ.filter fun X : ↑L3=>f' X=a):=by simp [f',hab.symm]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b →
        (univ.filter fun X : ↑L3=>f' X=c) =
        (univ.filter fun X : ↑L3=>f X=c):=by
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
          ∑ c∈(univ.erase a).erase b,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)];ring
    have hrest : ∑ c∈(univ.erase a).erase b,cWt6 f' c ^ 2 =
        ∑ c∈(univ.erase a).erase b,cWt6 f c ^ 2:=by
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
    have hclsA_eq : (univ.filter fun X : ↑L3=>f X=a)={A}:=hsing a A ha1 hAa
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
    have hcls_a' : (univ.filter fun X : ↑L3=>f' X=a)={C}:=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_singleton]
      by_cases hXA : X=A
      · subst hXA;simp [hab.symm,hAC]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · simp [hXC]
        · rw [if_neg hXC];simp only [hXC,iff_false]
          intro hXa
          exact hXA (mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hXa⟩))
    have hcls_b' : (univ.filter fun X : ↑L3=>f' X=b) =
        insert A (univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hXA,hab,hCd,hdb]
        · rw [if_neg hXC];simp [hXA]
    have hnotA_b : A∉(univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_d' : (univ.filter fun X : ↑L3=>f X=d) =
        insert C (univ.filter fun X : ↑L3=>f' X=d):=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
      by_cases hXA : X=A
      · subst hXA;simp [hAC,hAa,hda.symm,hdb.symm]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hCd]
        · rw [if_neg hXC];simp [hXC]
    have hnotC_d : C∉(univ.filter fun X : ↑L3=>f' X=d):=by
      simp [f',hAC.symm,hda.symm]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b→ c≠d →
        (univ.filter fun X : ↑L3=>f' X=c) =
        (univ.filter fun X : ↑L3=>f X=c):=by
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
          ∑ c∈((univ.erase a).erase b).erase d,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hdb,mem_erase.mpr ⟨hda,mem_univ d⟩⟩)]
      ring
    have hrest : ∑ c∈((univ.erase a).erase b).erase d,cWt6 f' c ^ 2 =
        ∑ c∈((univ.erase a).erase b).erase d,cWt6 f c ^ 2:=by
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
    have hclsA_eq : (univ.filter fun X : ↑L3=>f X=a)={A}:=hsing a A ha1 hAa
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
    have hcls_a' : (univ.filter fun X : ↑L3=>f' X=a)={C}:=by
      ext X;simp only [f',mem_filter,mem_univ,true_and,mem_singleton]
      by_cases hXA : X=A
      · subst hXA;simp [hab.symm,hAC]
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · simp [hXC]
        · rw [if_neg hXC];simp only [hXC,iff_false]
          intro hXa
          exact hXA (mem_singleton.mp (hclsA_eq ▸ mem_filter.mpr ⟨mem_univ _,hXa⟩))
    have hcls_b' : insert C (univ.filter fun X : ↑L3=>f' X=b) =
        insert A (univ.filter fun X : ↑L3=>f X=b):=by
      ext X;simp only [f',mem_insert,mem_filter,mem_univ,true_and]
      by_cases hXA : X=A
      · subst hXA;simp
      · rw [if_neg hXA]
        by_cases hXC : X=C
        · subst hXC;simp [hCb]
        · rw [if_neg hXC];simp [hXA,hXC]
    have hnotC_b' : C∉(univ.filter fun X : ↑L3=>f' X=b):=by
      simp [f',hAC.symm,hab]
    have hnotA_b : A∉(univ.filter fun X : ↑L3=>f X=b):=by simp [hAa,hab]
    have hcls_o : ∀ c : Fin 6,c≠a→ c≠b →
        (univ.filter fun X : ↑L3=>f' X=c) =
        (univ.filter fun X : ↑L3=>f X=c):=by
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
          ∑ c∈(univ.erase a).erase b,cWt6 g c ^ 2:=by
      intro g;dsimp only [score]
      rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)];ring
    have hrest : ∑ c∈(univ.erase a).erase b,cWt6 f' c ^ 2 =
        ∑ c∈(univ.erase a).erase b,cWt6 f c ^ 2:=by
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
    univ.filter fun g =>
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
private def cWtK {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  ∑ B∈univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSzK {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  (univ.filter fun B : ↑L3=>f B=c).card
private def cN4K {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  (univ.filter fun B : ↑L3=>f B=c∧B.1.card=4).card
private lemma cScWK {L3 : Finset B13} {k : ℕ}
    (f : ↑L3→ Fin k) (hf : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B) (c : Fin k) :
    (cS f c).card=cWtK f c:=by
  let cls:=univ.filter fun B : ↑L3=>f B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=fun B₁ h1 B₂ h2 hne=>by
    show Disjoint B₁.1 B₂.1;rw [disjoint_iff_inter_eq_empty];by_contra hne'
    exact hf B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS f c=cls.biUnion fun B=>B.1:=by ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj];rfl
private lemma cSCE {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (e : Fin k ≃ Fin k) (c : Fin k) :
    cSzK (e ∘ f) c=cSzK f (e.symm c)∧
    cWtK (e ∘ f) c=cWtK f (e.symm c)∧
    cN4K (e ∘ f) c=cN4K f (e.symm c):=by
  have hflt : (univ.filter fun B : ↑L3=>(e ∘ f) B=c) =
      univ.filter fun B : ↑L3=>f B=e.symm c:=by
    ext B;simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun h=>by rw [← h,e.symm_apply_apply],fun h=>by rw [h,e.apply_symm_apply]⟩
  have hflt4 : (univ.filter fun B : ↑L3=>(e ∘ f) B=c∧B.1.card=4) =
      univ.filter fun B : ↑L3=>f B=e.symm c∧B.1.card=4:=by
    ext B;simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨h,h4⟩=>⟨by rw [← h,e.symm_apply_apply],h4⟩,fun ⟨h,h4⟩=>⟨by rw [h,e.apply_symm_apply],h4⟩⟩
  exact ⟨congrArg Finset.card hflt,by unfold cWtK;rw [hflt],congrArg Finset.card hflt4⟩
private theorem tc_exists_sorted_equiv {L3 : Finset B13} {k : ℕ} (_hk : k=6∨k=7)
    (f : ↑L3→ Fin k) :
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i.1 < j.1 →
      cWtK (e ∘ f) j≤ cWtK (e ∘ f) i:=by
  let key (c : Fin k) : ℕ:=cWtK f c
  let ord : List (Fin k):=(List.finRange k).mergeSort (fun a b=>Nat.ble (key b) (key a))
  have hperm : ord.Perm (List.finRange k):=List.mergeSort_perm _ _
  have hlen : ord.length=k:=hperm.length_eq.trans (List.length_finRange)
  have hnd : ord.Nodup:=hperm.nodup_iff.mpr (List.nodup_finRange k)
  have hpw : ord.Pairwise (fun a b=>key b≤ key a):=by
    have hp:=List.pairwise_mergeSort (l:=List.finRange k) (le:=fun a b=>Nat.ble (key b) (key a))
      (fun a b c h1 h2=>Nat.ble_eq.mpr ((Nat.ble_eq.mp h2).trans (Nat.ble_eq.mp h1)))
      (fun a b=>by rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq];omega)
    exact hp.imp fun h=>Nat.ble_eq.mp h
  let g : Fin k→ Fin k:=fun i=>ord.get ⟨i.1,by omega⟩
  have hginj : Function.Injective g:=fun a b hab=>by
    have:=List.Nodup.get_inj_iff hnd |>.mp hab
    exact Fin.ext (Fin.mk.inj this)
  let e : Fin k ≃ Fin k:=(Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm
  refine ⟨e,fun i j hij=>?_⟩
  rw [(cSCE f e i).2.1,(cSCE f e j).2.1]
  have hei : e.symm i=ord.get ⟨i.1,by omega⟩:=rfl
  have hej : e.symm j=ord.get ⟨j.1,by omega⟩:=rfl
  rw [hei,hej]
  exact List.pairwise_iff_get.mp hpw ⟨i.1,by omega⟩ ⟨j.1,by omega⟩ hij
end TCEng

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(wc ∈ ([3360972, 3425484, 3426252, 4474572] : List ℕ)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(0 ≤ wc ∧ wc < 3361179 ∧ wc ≠ 3360972) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(3361179 ≤ wc ∧ wc < 3438492 ∧ wc ≠ 3425484 ∧ wc ≠ 3426252) → False

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
∀ (f : ↑L3 → Fin 6), let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) → (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
  ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤ ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2) →
(∀ i j : Fin 6, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(3438492 ≤ wc ∧ wc < 16777216 ∧ wc ≠ 4474572) → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hgeLo hle13 _hLlo _hLhi hW12 hb4 hn4 hno34 h6
  obtain ⟨c0, hc0⟩ := h6
  obtain ⟨f0, hf0, hsurj0, hwsq0⟩ := TCEng.exists_surj_wsq_max_k6 (by omega) c0 hc0
  obtain ⟨e, hsort⟩ := TCEng.tc_exists_sorted_equiv (Or.inl rfl) f0
  let f : ↑L3 → Fin 6 := e ∘ f0
  have hf : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := fun A B hAB hint heq =>
    hf0 A B hAB hint (e.injective heq)
  have hsurj : ∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c) := fun c => by
    change 1 ≤ TCEng.cSzK f c; rw [(TCEng.cSCE f0 e c).1]; exact hsurj0 (e.symm c)
  have hwsq : ∀ g : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) →
      (∀ c : Fin 6, 1 ≤ #(univ.filter fun X : ↑L3 => g X = c)) →
      ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => g X = c), #X.1) ^ 2 ≤
      ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2 := fun g hg hgs => by
    have hgs' : ∀ c : Fin 6, ∃ B : ↑L3, g B = c := fun c => by
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (hgs c); exact ⟨B, (mem_filter.mp hB).2⟩
    have heq : ∑ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2 =
        ∑ c : Fin 6, TCEng.cWt6 f0 c ^ 2 := by
      have h1 : ∀ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) ^ 2 =
          TCEng.cWt6 f0 (e.symm c) ^ 2 := fun c => by
        change TCEng.cWtK f c ^ 2 = _; rw [(TCEng.cSCE f0 e c).2.1]; rfl
      simp_rw [h1]; exact Equiv.sum_comp e.symm (fun c => TCEng.cWt6 f0 c ^ 2)
    rw [heq]; exact hwsq0 g hg hgs'
  have hwt_lt : ∀ c : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) < 16 := fun c => by
    change TCEng.cWtK f c < 16
    rw [← TCEng.cScWK f hf c]
    have hle : (TCEng.cS f c).card ≤ (univ : Finset (Fin 13)).card := card_le_card (subset_univ _)
    rw [card_univ, Fintype.card_fin] at hle; omega
  let wc := ∑ i : Fin 6, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1
  have hwc_lt : wc < 16777216 := by
    dsimp only [wc]; rw [Fin.sum_univ_six]
    have h0 := hwt_lt 0; have h1 := hwt_lt 1; have h2 := hwt_lt 2
    have h3 := hwt_lt 3; have h4 := hwt_lt 4; have h5 := hwt_lt 5
    norm_num at h0 h1 h2 h3 h4 h5 ⊢; omega
  by_cases hs0 : wc ∈ ([3360972, 3425484, 3426252, 4474572] : List ℕ)
  · exact h1 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort hs0
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs0
    by_cases hr0 : wc < 3361179
    · exact h2 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 0 ≤ wc ∧ wc < 3361179 ∧ wc ≠ 3360972 from ⟨by omega, by omega, hs0.1⟩)
    ·
      by_cases hr1 : wc < 3438492
      · exact h3 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3361179 ≤ wc ∧ wc < 3438492 ∧ wc ≠ 3425484 ∧ wc ≠ 3426252 from ⟨by omega, by omega, hs0.2.1, hs0.2.2.1⟩)
      ·
        exact h4 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hwsq hsort (show 3438492 ≤ wc ∧ wc < 16777216 ∧ wc ≠ 4474572 from ⟨by omega, by omega, hs0.2.2.2⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
