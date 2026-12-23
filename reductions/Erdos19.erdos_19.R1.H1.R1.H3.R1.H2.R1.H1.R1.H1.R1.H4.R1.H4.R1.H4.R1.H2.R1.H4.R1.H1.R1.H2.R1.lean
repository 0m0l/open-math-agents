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
set_option maxHeartbeats 600000 in
private theorem exists_wsq_max_k7 {L3 : Finset B13}
    (hpos : ∀ B∈L3,1≤ B.card)
    (hno6 : ¬ ∃ c3 : ↑L3→ Fin 6,∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hex7 : ∃ c3 : ↑L3→ Fin 7,∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B) :
    ∃ f : ↑L3→ Fin 7,
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)∧
      (∀ c : Fin 7,1≤ cSzK f c)∧
      (∀ a b : Fin 7,a≠b→ ∀ A : ↑L3,f A=a →
        (cSzK f a=1∨cWtK f a < cWtK f b+A.1.card) →
        ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty):=by
  let S : Finset (↑L3→ Fin 7):=univ.filter fun g =>
    ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ g A≠g B
  obtain ⟨f0,hf0⟩:=hex7
  have hSne : S.Nonempty:=⟨f0,mem_filter.mpr ⟨mem_univ _,hf0⟩⟩
  obtain ⟨f,hfS,hfmax⟩:=Finset.exists_max_image S (fun g=>∑ c : Fin 7,cWtK g c ^ 2) hSne
  have hfprop:=(mem_filter.mp hfS).2
  have hsurj : ∀ c : Fin 7,1≤ cSzK f c:=fun c=>by
    by_contra hlt
    have hc0 : cSzK f c=0:=by omega
    have hnone : ∀ X : ↑L3,f X≠c:=fun X hX=>by
      have : 0 < cSzK f c:=card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,hX⟩⟩;omega
    let g6 : ↑L3→ Fin 6:=fun X =>
      if h : (f X).1 < c.1 then ⟨(f X).1,by have:=c.2;omega⟩
      else ⟨(f X).1 - 1,by have:=(f X).2;have hne : (f X).1≠c.1:=fun h'=>hnone X (Fin.ext h');omega⟩
    apply hno6;refine ⟨g6,fun A B hAB hint heq=>?_⟩
    have hne:=hfprop A B hAB hint
    have hv:=congrArg Fin.val heq;dsimp only [g6] at hv
    have hAn : (f A).1≠c.1:=fun h=>hnone A (Fin.ext h)
    have hBn : (f B).1≠c.1:=fun h=>hnone B (Fin.ext h)
    split_ifs at hv with hA hB hB'
    · exact hne (Fin.ext hv)
    · simp only at hv;omega
    · simp only at hv;omega
    · simp only at hv;exact hne (Fin.ext (by omega))
  refine ⟨f,hfprop,hsurj,fun a b hab A hAa hcond=>?_⟩
  by_contra hno;push Not at hno
  let f' : ↑L3→ Fin 7:=fun X=>if X=A then b else f X
  have hf'prop : ∀ X Y : ↑L3,X≠Y→ (X.1∩Y.1).Nonempty→ f' X≠f' Y:=fun X Y hXY hint=>by
    dsimp only [f'];by_cases hXA : X=A <;> by_cases hYA : Y=A
    · exact absurd (hXA.trans hYA.symm) hXY
    · rw [if_pos hXA,if_neg hYA];subst hXA;intro hYb;exact hint.ne_empty (hno Y hYb.symm)
    · rw [if_neg hXA,if_pos hYA];subst hYA;intro hXb;exact hint.ne_empty (by rw [inter_comm];exact hno X hXb)
    · rw [if_neg hXA,if_neg hYA];exact hfprop X Y hXY hint
  have hcls_b : (univ.filter fun X : ↑L3=>f' X=b)=insert A (univ.filter fun X : ↑L3=>f X=b):=by
    ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
    by_cases hXA : X=A <;> simp [hXA]
  have hcls_a : (univ.filter fun X : ↑L3=>f X=a)=insert A (univ.filter fun X : ↑L3=>f' X=a):=by
    ext X;simp only [f',mem_filter,mem_univ,true_and,mem_insert]
    by_cases hXA : X=A
    · subst hXA;simp [hAa,hab.symm]
    · simp [hXA]
  have hwb' : cWtK f' b=cWtK f b+A.1.card:=by
    dsimp only [cWtK];rw [hcls_b,sum_insert (by simp [hAa,hab]),add_comm]
  have hwa : cWtK f a=cWtK f' a+A.1.card:=by
    dsimp only [cWtK];rw [hcls_a,sum_insert (by simp [f',hab.symm]),add_comm]
  have hother : ∀ c : Fin 7,c≠a→ c≠b→ cWtK f' c=cWtK f c:=fun c hca hcb=>by
    dsimp only [cWtK];congr 1;ext X;simp only [f',mem_filter,mem_univ,true_and]
    by_cases hXA : X=A
    · subst hXA;simp [hcb.symm,hAa,hca.symm]
    · simp [hXA]
  have hle_max:=hfmax f' (mem_filter.mpr ⟨mem_univ _,hf'prop⟩)
  have hdiff : ∑ c : Fin 7,cWtK f' c ^ 2+(cWtK f a ^ 2+cWtK f b ^ 2) =
      ∑ c : Fin 7,cWtK f c ^ 2+(cWtK f' a ^ 2+cWtK f' b ^ 2):=by
    have hsplit : ∀ g : ↑L3→ Fin 7,∑ c : Fin 7,cWtK g c ^ 2 =
        cWtK g a ^ 2+cWtK g b ^ 2+∑ c∈(univ.erase a).erase b,cWtK g c ^ 2:=fun g=>by
      rw [← add_sum_erase univ (fun c=>cWtK g c ^ 2) (mem_univ a),
          ← add_sum_erase (univ.erase a) (fun c=>cWtK g c ^ 2) (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)]
      ring
    rw [hsplit f',hsplit f,sum_congr rfl fun c hc=>by
      rw [hother c (ne_of_mem_erase (mem_of_mem_erase hc)) (ne_of_mem_erase hc)]]
    ring
  have hApos : 1≤ A.1.card:=hpos A.1 A.2
  have hwb_pos : 1≤ cWtK f b:=by
    obtain ⟨B,hB⟩:=card_pos.mp (by have:=hsurj b;omega : 0 < cSzK f b)
    have:=single_le_sum (f:=fun X : ↑L3=>X.1.card) (fun _ _=>Nat.zero_le _) hB
    have:=hpos B.1 B.2;dsimp only [cWtK];omega
  rcases hcond with h1 | hlt
  · have hwa_eq : cWtK f' a=0:=by
      have hsing : (univ.filter fun X : ↑L3=>f X=a)={A} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ A,hAa⟩))
          (by rw [card_singleton];exact h1.le)).symm
      have hwaA : cWtK f a=A.1.card:=by dsimp only [cWtK];rw [hsing,sum_singleton]
      omega
    nlinarith
  · nlinarith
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

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
∀ (f : ↑L3 → Fin 7), let wc := ∑ i : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 7, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ a b : Fin 7, a ≠ b → ∀ A : ↑L3, f A = a →
  (#(univ.filter fun X : ↑L3 => f X = a) = 1 ∨ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = a), #X.1 < ∑ X ∈ univ.filter (fun X : ↑L3 => f X = b), #X.1 + #A.1) →
  ∃ B : ↑L3, f B = b ∧ (A.1 ∩ B.1).Nonempty) →
(∀ i j : Fin 7, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(wc = 53757132) → False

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
∀ (f : ↑L3 → Fin 7), let wc := ∑ i : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 7, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ a b : Fin 7, a ≠ b → ∀ A : ↑L3, f A = a →
  (#(univ.filter fun X : ↑L3 => f X = a) = 1 ∨ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = a), #X.1 < ∑ X ∈ univ.filter (fun X : ↑L3 => f X = b), #X.1 + #A.1) →
  ∃ B : ↑L3, f B = b ∧ (A.1 ∩ B.1).Nonempty) →
(∀ i j : Fin 7, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(0 ≤ wc ∧ wc < 53692059) → False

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
∀ (f : ↑L3 → Fin 7), let wc := ∑ i : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 7, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ a b : Fin 7, a ≠ b → ∀ A : ↑L3, f A = a →
  (#(univ.filter fun X : ↑L3 => f X = a) = 1 ∨ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = a), #X.1 < ∑ X ∈ univ.filter (fun X : ↑L3 => f X = b), #X.1 + #A.1) →
  ∃ B : ↑L3, f B = b ∧ (A.1 ∩ B.1).Nonempty) →
(∀ i j : Fin 7, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(53692059 ≤ wc ∧ wc < 53765802 ∧ wc ≠ 53757132) → False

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
∀ (f : ↑L3 → Fin 7), let wc := ∑ i : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1;
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) →
(∀ c : Fin 7, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c)) →
(∀ a b : Fin 7, a ≠ b → ∀ A : ↑L3, f A = a →
  (#(univ.filter fun X : ↑L3 => f X = a) = 1 ∨ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = a), #X.1 < ∑ X ∈ univ.filter (fun X : ↑L3 => f X = b), #X.1 + #A.1) →
  ∃ B : ↑L3, f B = b ∧ (A.1 ∩ B.1).Nonempty) →
(∀ i j : Fin 7, i.1 < j.1 → ∑ X ∈ univ.filter (fun X : ↑L3 => f X = j), #X.1 ≤ ∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) →
(53765802 ≤ wc ∧ wc < 268435456) → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hgeLo hle13 _hLlo _hLhi hW12 hb4 hn4 hno34 hn6 h7
  have hpos : ∀ B ∈ L3, 1 ≤ #B := fun B hB => by have := (mem_filter.mp hB).2; omega
  obtain ⟨f0, hf0, hsurj0, hfw0⟩ := TCEng.exists_wsq_max_k7 hpos hn6 h7
  obtain ⟨e, hsort⟩ := TCEng.tc_exists_sorted_equiv (Or.inr rfl) f0
  let f : ↑L3 → Fin 7 := e ∘ f0
  have hf : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := fun A B hAB hint heq =>
    hf0 A B hAB hint (e.injective heq)
  have hsurj : ∀ c : Fin 7, 1 ≤ #(univ.filter fun X : ↑L3 => f X = c) := fun c => by
    change 1 ≤ TCEng.cSzK f c; rw [(TCEng.cSCE f0 e c).1]; exact hsurj0 (e.symm c)
  have hfw : ∀ a b : Fin 7, a ≠ b → ∀ A : ↑L3, f A = a →
      (#(univ.filter fun X : ↑L3 => f X = a) = 1 ∨
       ∑ X ∈ univ.filter (fun X : ↑L3 => f X = a), #X.1 < ∑ X ∈ univ.filter (fun X : ↑L3 => f X = b), #X.1 + #A.1) →
      ∃ B : ↑L3, f B = b ∧ (A.1 ∩ B.1).Nonempty := fun a b hab A hAa hcond => by
    change TCEng.cSzK f a = 1 ∨ TCEng.cWtK f a < TCEng.cWtK f b + #A.1 at hcond
    rw [(TCEng.cSCE f0 e a).1, (TCEng.cSCE f0 e a).2.1, (TCEng.cSCE f0 e b).2.1] at hcond
    have hAa' : f0 A = e.symm a := by rw [← hAa]; exact (e.symm_apply_apply _).symm
    obtain ⟨B, hB, hint⟩ := hfw0 (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h)) A hAa' hcond
    exact ⟨B, by dsimp only [f]; rw [Function.comp_apply, hB, e.apply_symm_apply], hint⟩
  have hwt_lt : ∀ c : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = c), #X.1) < 16 := fun c => by
    change TCEng.cWtK f c < 16
    rw [← TCEng.cScWK f hf c]
    have hle : (TCEng.cS f c).card ≤ (univ : Finset (Fin 13)).card := card_le_card (subset_univ _)
    rw [card_univ, Fintype.card_fin] at hle; omega
  let wc := ∑ i : Fin 7, (∑ X ∈ univ.filter (fun X : ↑L3 => f X = i), #X.1) * 16 ^ i.1
  have hwc_lt : wc < 268435456 := by
    dsimp only [wc]; rw [Fin.sum_univ_seven]
    have h0 := hwt_lt 0; have h1 := hwt_lt 1; have h2 := hwt_lt 2
    have h3 := hwt_lt 3; have h4 := hwt_lt 4; have h5 := hwt_lt 5; have h6 := hwt_lt 6
    norm_num at h0 h1 h2 h3 h4 h5 h6 ⊢; omega
  by_cases hs0 : wc = 53757132
  · exact h1 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hfw hsort hs0
  ·
    by_cases hr0 : wc < 53692059
    · exact h2 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hfw hsort (show 0 ≤ wc ∧ wc < 53692059 from ⟨by omega, by omega⟩)
    ·
      by_cases hr1 : wc < 53765802
      · exact h3 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hfw hsort (show 53692059 ≤ wc ∧ wc < 53765802 ∧ wc ≠ 53757132 from ⟨by omega, by omega, hs0⟩)
      ·
        exact h4 L hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f hf hsurj hfw hsort (show 53765802 ≤ wc ∧ wc < 268435456 from ⟨by omega, by omega⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
