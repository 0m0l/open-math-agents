import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Finite n=13 leaf closure for Erdos #19. -/

namespace K6Eng
open Finset
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private lemma stM (E : Finset B13) (hE2 : ∀ e∈E,e.card=2) :
    ∀ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f →
      (∀ i : Fin r,i.1+1≤ (E.filter fun e=>f i∈e).card) →
      ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ i : Fin r,∃ e∈M,f i∈e:=by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
    have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0,hM0E,hM0match,hM0cov⟩:=ih f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩
    let A' : B13:=univ.image f'
    have hA'card : A'.card=r:=by rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin]
    let M' : Finset B13:=M0.filter fun e=>(e∩A').Nonempty
    have hM'E : M'⊆E:=(filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁∈M',∀ e₂∈M',e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u∈A',∃ e∈M',u∈e:=fun u hu=>by
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      obtain ⟨e,heM0,hfe⟩:=hM0cov i
      exact ⟨e,mem_filter.mpr ⟨heM0,⟨f' i,mem_inter.mpr ⟨hfe,mem_image_of_mem f' (mem_univ i)⟩⟩⟩,hfe⟩
    let v : Fin 13:=f ⟨r,by omega⟩
    by_cases hvcov : ∃ e∈M',v∈e
    · refine ⟨M',hM'E,hM'match,fun i=>?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
        rw [hfeq];exact hvcov
    · push Not at hvcov
      let badPart (e : B13) : B13:=if e⊆A' then e else e \ A'
      let BAD : B13:=M'.biUnion badPart
      have hbad_le : BAD.card≤ r:=by
        have h1 : BAD.card≤ ∑ e∈M',(badPart e).card:=card_biUnion_le
        have h2 : ∑ e∈M',(badPart e).card=∑ e∈M',(e∩A').card:=by
          refine sum_congr rfl fun e he=>?_
          have he2 : e.card=2:=hE2 e (hM'E he)
          have hpos : 1≤ (e∩A').card:=card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e∩A').card+(e \ A').card=e.card:=card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e∩A').card < 2:=by
              by_contra hge
              have heq : e∩A'=e:=eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set B13).PairwiseDisjoint (fun e=>e∩A'):=fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e=>e∩A')⊆A':=biUnion_subset.mpr fun _ _=>inter_subset_right
        have h3 : ∑ e∈M',(e∩A').card≤ r:=by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev:=E.filter fun e=>v∈e
      let Nv : B13:=Ev.biUnion fun e=>e.erase v
      have hNv_card : Nv.card=Ev.card:=by
        have hpw : (Ev : Set B13).PairwiseDisjoint (fun e=>e.erase v):=fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2=>by
            have he1:=hE2 e₁ (mem_filter.mp h1).1
            have he2:=hE2 e₂ (mem_filter.mp h2).1
            have hvw : v≠w:=(mem_erase.mp hw1).1.symm
            have h1eq : e₁={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw,he1])).symm
            have h2eq : e₂={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw,he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e∈Ev,(e.erase v).card
            = ∑ _e∈Ev,1:=sum_congr rfl fun e he=>by
                rw [card_erase_of_mem (mem_filter.mp he).2,hE2 e (mem_filter.mp he).1]
          _=Ev.card:=by simp
      have hNv_ge : r+1≤ Nv.card:=by rw [hNv_card];exact hdeg ⟨r,by omega⟩
      have hex_w : ∃ w∈Nv,w∉BAD:=by
        by_contra hall;push Not at hall
        have:=card_le_card (show Nv⊆BAD from hall);omega
      obtain ⟨w,hwNv,hwnotBAD⟩:=hex_w
      obtain ⟨evw,hevw_Ev,hw_er⟩:=mem_biUnion.mp hwNv
      have hevw_E : evw∈E:=(mem_filter.mp hevw_Ev).1
      have hv_evw : v∈evw:=(mem_filter.mp hevw_Ev).2
      have hvw_ne : v≠w:=(mem_erase.mp hw_er).1.symm
      have hw_evw : w∈evw:=(mem_erase.mp hw_er).2
      have hevw_eq : evw={v,w}:=(eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne,hE2 evw hevw_E])).symm
      have hvw_E : ({v,w} : B13)∈E:=hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0∈M',w∈e0
      · obtain ⟨e0,he0M',hwe0⟩:=hwM'
        have hnot_sub : ¬ (e0⊆A'):=fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by dsimp only [badPart];rw [if_pos hsub];exact hwe0⟩)
        have hwA' : w∈A':=by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by
            dsimp only [badPart];rw [if_neg hnot_sub];exact mem_sdiff.mpr ⟨hwe0,hwnotA'⟩⟩)
        let M : Finset B13:=insert ({v,w} : B13) (M'.erase e0)
        have hME : M⊆E:=insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e∈M'.erase e0,Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · let u:=f' ⟨i.1,hi⟩
          have huA' : u∈A':=mem_image_of_mem f' (mem_univ _)
          by_cases huw : u=w
          · exact ⟨{v,w},mem_insert_self _ _,by change u∈{v,w};rw [huw];simp⟩
          · obtain ⟨e,heM',hue⟩:=hM'cov u huA'
            have hene0 : e≠e0:=fun heq=>by
              subst heq
              have hpair : ({u,w} : B13)⊆e:=insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e={u,w}:=(eq_of_subset_of_card_le hpair (by rw [card_pair huw,hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e,mem_insert_of_mem (mem_erase.mpr ⟨hene0,heM'⟩),hue⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset B13:=insert ({v,w} : B13) M'
        have hME : M⊆E:=insert_subset hvw_E hM'E
        have hdisj_new : ∀ e∈M',Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e,heM',hfe⟩:=hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e,mem_insert_of_mem heM',hfe⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
private lemma star_acyclic (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (T : B13) (s : Fin 13)
    (hstar : ∀ e∈E,e⊆T→ s∈e) :
    ∀ B⊆T,B.Nonempty→ ∃ x∈B,(E.filter fun e=>x∈e∧e⊆B).card≤ 1:=by
  intro B hBT ⟨y,hyB⟩
  by_cases hex : ∃ x∈B,x≠s
  · obtain ⟨x,hxB,hxs⟩:=hex
    refine ⟨x,hxB,?_⟩
    have hsub : (E.filter fun e=>x∈e∧e⊆B)⊆{{x,s}}:=by
      intro e he
      obtain ⟨heE,hxe,heB⟩:=mem_filter.mp he
      have hse : s∈e:=hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs,hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y,hyB,?_⟩
    have hB1 : B.card≤ 1:=(card_le_card (show B⊆{s} from fun z hz=>mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e=>y∈e∧e⊆B).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro e he
      have:=(card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this;omega
    omega
private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k→ ℕ),
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i≤ j→ f (e i)≤ f (e j)
  | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | k+1,f=>by
    obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e',he'⟩:=exists_monotone_perm k (fun i=>f (cmin.succAbove i))
    let toFun : Fin (k+1)→ Fin (k+1):=Fin.cases cmin (fun i=>cmin.succAbove (e' i))
    have hinj : Function.Injective toFun:=fun a b hab=>by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero=>rfl
        | succ j=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j=>simp only [toFun,Fin.cases_succ] at hab;exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj),fun i j hij=>?_⟩
    cases i using Fin.cases with
    | zero=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_zero];exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero=>exact absurd hij (by simp)
      | succ j'=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_succ];exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
private lemma exists_staircase_enum (At : B13) (score : Fin 13→ ℕ)
    (hcnt : ∀ b : ℕ,(At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,i.1+1≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_contra hlt
  have hle : score (f i)≤ i.1:=by omega
  let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
  have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
    intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card=i.1+1:=by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
      (fun _ _=>mem_univ _)
      (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
      (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
        mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
      (by rw [card_univ,Fintype.card_fin])
  have:=(card_le_card hsub_le).trans (hcnt i.1);omega
set_option maxHeartbeats 800000 in
private lemma cKS1 (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k→ Finset B13)
    (_hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_all : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,v≠s0 →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
  let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧rem0 v=13 - k
  let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
  let IsMatch (Mset : Finset B13) : Prop :=
    Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
  have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
    ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
  have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
    rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
  have hmax : ∃ Mlast,IsMatch Mlast∧∀ M',IsMatch M'→ M'.card≤ Mlast.card:=by
    let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
    have hSne : S.Nonempty:=by
      obtain ⟨m,hm⟩:=hQ_ex
      exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
    obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
    obtain ⟨Mlast,hML,hMcard⟩:=(mem_filter.mp hmmaxS).2
    refine ⟨Mlast,hML,fun M' hM'=>?_⟩
    have hm' : M'.card∈S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
    have:=hmmax_ge _ hm';dsimp only [id] at this;omega
  obtain ⟨Mlast,⟨hMl_sub,hMl_match⟩,hMl_max⟩:=hmax
  let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
  have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
    ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
    constructor
    · rintro ⟨c,hc⟩;split_ifs at hc with hcl
      · exact Or.inr hc
      · exact Or.inl ⟨c,hc⟩
    · rintro (⟨c,hc⟩ | he)
      · by_cases hcl : c=c_last
        · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
        · exact ⟨c,by rw [if_neg hcl];exact hc⟩
      · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
  have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
    intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
    · exact hMl_match e₁ h1 e₂ h2 hne
    · exact hN0_match c e₁ h1 e₂ h2 hne
  have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
    intro A e he;dsimp only [N] at he;split_ifs at he with hcl
    · refine disjoint_right.mpr fun v hve hvA=>?_
      have hvT0 : v∈T0:=(mem_filter.mp (hMl_sub he)).2 hve
      exact (mem_filter.mp hvT0).2.1 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
    · exact hN0_disjB A e he
  obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
  have hM_le0 : ∀ v : Fin 13,
      ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
  · have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1;omega
  · let Tset:=Finset.univ.filter fun v : Fin 13 =>
      k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
    refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
      (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2:=(mem_sdiff.mp he).1
    have henotN:=(mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
    have henotMl : e∉Mlast:=fun h=>henotN (mem_union_right _ h)
    have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
    have he_sub_T0 : e⊆T0:=by
      intro v hve
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have hvs0 : v≠s0:=fun h=>hs0not (h ▸ hve)
      have hrem0_eq : rem0 v=13 - k:=by
        have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1 ⊢;omega
      refine mem_filter.mpr ⟨mem_univ _,?_,hrem0_eq⟩
      intro hvSl
      obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
      have:=hrem_Slast A hAc v hvA hvs0
      change rem0 v≤ 12 - k at this;omega
    have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
    have he_disj_Ml : ∀ e'∈Mlast,Disjoint e e':=by
      intro e' he'
      refine disjoint_left.mpr fun v hve hve'=>?_
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).1
      have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
      have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=by
        intro hh;exact (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ he')
      have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
          ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
        rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
      have hlt:=card_lt_card hssub
      have:=hrem_all v;omega
    have hM' : IsMatch (insert e Mlast):=by
      refine ⟨insert_subset he_av hMl_sub,fun e1 h1 e2 h2 hne=>?_⟩
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact he_disj_Ml e2 h2'
      · exact (he_disj_Ml e1 h1').symm
      · exact hMl_match e1 h1' e2 h2' hne
    have hle:=hMl_max (insert e Mlast) hM'
    rw [card_insert_of_notMem henotMl] at hle;omega
set_option maxHeartbeats 800000 in
private lemma cKSS (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ s∉A.1)
    (hSl_lt : (Finset.univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1).card < 14 - k)
    (N0 : Fin k→ Finset B13)
    (hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_s : ((L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0).card≤ 14 - k)
    (hrem_other : ∀ v : Fin 13,v≠s →
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,
      ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card
  by_cases hs13 : rem0 s≤ 13 - k
  · exact cKS1 L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by by_cases hvs : v=s;subst hvs;exact hs13;exact hrem_other v hvs)
      (fun A hAc v hv _=>hrem_Slast A hAc v hv)
  · have hs14 : rem0 s=14 - k:=by dsimp only [rem0] at hs13 ⊢;omega
    let Slast : B13:=Finset.univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
    have hs_not_Sl : s∉Slast:=fun h=>by
      obtain ⟨A,hAc,hsA⟩:=(mem_filter.mp h).2;exact hs_not A hAc hsA
    let Evs : Finset B13:=(L.filter fun e=>e.card=2∧s∈e) \ Finset.univ.biUnion N0
    have hex_e0 : ∃ e0∈Evs,Disjoint e0 Slast:=by
      by_contra hno
      push Not at hno
      have hhas : ∀ e∈Evs,∃ u∈Slast,u∈e:=fun e he=>by
        obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (hno e he)
        exact ⟨u,hu2,hu1⟩
      have hinj : Set.InjOn (fun e=>if he : e∈Evs then (hhas e he).choose else s) (Evs : Set B13):=by
        intro e1 h1 e2 h2 heq
        have h1' : e1∈Evs:=Finset.mem_coe.mp h1
        have h2' : e2∈Evs:=Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1',dif_pos h2'] at heq
        set u:=(hhas e1 h1').choose
        have huSl : u∈Slast:=(hhas e1 h1').choose_spec.1
        have hu1 : u∈e1:=(hhas e1 h1').choose_spec.2
        have hu2 : u∈e2:=heq ▸ (hhas e2 h2').choose_spec.2
        have hus : u≠s:=fun h=>hs_not_Sl (h ▸ huSl)
        have h1f:=mem_filter.mp (mem_sdiff.mp h1').1
        have h2f:=mem_filter.mp (mem_sdiff.mp h2').1
        have hpair : ∀ e : B13,e.card=2→ s∈e→ u∈e→ e={s,u}:=fun e hec hse hue =>
          eq_of_subset_of_card_le
            (insert_subset hse (singleton_subset_iff.mpr hue))
            (by rw [card_pair hus.symm];omega) |>.symm
        exact (hpair e1 h1f.2.1 h1f.2.2 hu1).trans (hpair e2 h2f.2.1 h2f.2.2 hu2).symm
      have himg : Evs.image (fun e=>if he : e∈Evs then (hhas e he).choose else s)⊆Slast:=by
        intro u hu
        obtain ⟨e,he,rfl⟩:=mem_image.mp hu
        rw [dif_pos he];exact (hhas e he).choose_spec.1
      have hc1:=card_image_of_injOn hinj
      have hc2:=card_le_card himg
      have hEvs : Evs.card=14 - k:=hs14
      change Slast.card < 14 - k at hSl_lt
      omega
    obtain ⟨e0,he0_Evs,he0_disj_Sl⟩:=hex_e0
    have he0_L2 : e0∈L2:=mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he0_Evs).1).1,
      (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.1⟩
    have he0_s : s∈e0:=(mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.2
    have he0_notN0 : e0∉Finset.univ.biUnion N0:=(mem_sdiff.mp he0_Evs).2
    let T0 : B13:=Finset.univ.filter fun v=>v∉Slast∧v∉e0∧rem0 v=13 - k
    let Eavail : Finset B13:=(L2 \ Finset.univ.biUnion N0).filter fun e=>e⊆T0
    let IsMatch (Mset : Finset B13) : Prop :=
      Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
    have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
      ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
    have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
      rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
    have hmax : ∃ Mrest,IsMatch Mrest∧∀ M',IsMatch M'→ M'.card≤ Mrest.card:=by
      let S:=(Finset.range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
      have hSne : S.Nonempty:=by
        obtain ⟨m,hm⟩:=hQ_ex
        exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
      obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
      obtain ⟨Mrest,hMR,_⟩:=(mem_filter.mp hmmaxS).2
      refine ⟨Mrest,hMR,fun M' hM'=>?_⟩
      have hm' : M'.card∈S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
      have:=hmmax_ge _ hm';dsimp only [id] at this;omega
    obtain ⟨Mrest,⟨hMr_sub,hMr_match⟩,hMr_max⟩:=hmax
    have he0_disj_Mr : ∀ e∈Mrest,Disjoint e0 e:=fun e he =>
      disjoint_right.mpr fun v hve hve0=>(mem_filter.mp ((mem_filter.mp (hMr_sub he)).2 hve)).2.2.1 hve0
    let Mlast : Finset B13:=insert e0 Mrest
    let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
    have hN_bi : Finset.univ.biUnion N=Finset.univ.biUnion N0∪Mlast:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
      constructor
      · rintro ⟨c,hc⟩;split_ifs at hc with hcl
        · exact Or.inr hc
        · exact Or.inl ⟨c,hc⟩
      · rintro (⟨c,hc⟩ | he)
        · by_cases hcl : c=c_last
          · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
          · exact ⟨c,by rw [if_neg hcl];exact hc⟩
        · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
    have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
      intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he0_disj_Mr e₂ h2'
        · exact (he0_disj_Mr e₁ h1').symm
        · exact hMr_match e₁ h1' e₂ h2' hne
      · exact hN0_match c e₁ h1 e₂ h2 hne
    have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
      intro A e he;dsimp only [N] at he;split_ifs at he with hcl
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_right.mpr fun v hve0 hvA =>
            disjoint_left.mp he0_disj_Sl hve0 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
        · exact disjoint_right.mpr fun v hve hvA =>
            (mem_filter.mp ((mem_filter.mp (hMr_sub he')).2 hve)).2.1
              (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
      · exact hN0_disjB A e he
    obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
    have hM_le0 : ∀ v : Fin 13,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ rem0 v:=fun v=>by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v∈e0,
        ((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card < rem0 v:=by
      intro v hve0
      have hEv_in : e0∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1,(mem_filter.mp he0_L2).2,hve0⟩,he0_notN0⟩
      have hEv_not : e0∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
    · by_cases hvs : v=s
      · rw [hvs];have hlt:=hM_lt_e0 s he0_s;dsimp only [rem0] at hlt;omega
      · have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1;omega
    · let Tset:=Finset.univ.filter fun v : Fin 13 =>
        k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13
      refine star_acyclic ((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N)
        (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2:=(mem_sdiff.mp he).1
      have henotN:=(mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e∉Finset.univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
      have henotMr : e∉Mrest:=fun h=>henotN (mem_union_right _ (mem_insert_of_mem h))
      have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
      have he_sub_T0 : e⊆T0:=by
        intro v hve
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have hrem0_eq : rem0 v=13 - k:=by
          have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1 ⊢;omega
        refine mem_filter.mpr ⟨mem_univ _,?_,?_,hrem0_eq⟩
        · intro hvSl
          obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
          have:=hrem_Slast A hAc v hvA;change rem0 v≤ 12 - k at this;omega
        · intro hve0
          have hlt:=hM_lt_e0 v hve0;omega
      have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
      have he_disj_Mr : ∀ e'∈Mrest,Disjoint e e':=by
        intro e' he'
        refine disjoint_left.mpr fun v hve hve'=>?_
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).1
        have he'notN0 : e'∉Finset.univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
        have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N:=fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N) ⊂
            ((L.filter fun f=>f.card=2∧v∈f) \ Finset.univ.biUnion N0):=by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
          rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
        have hlt:=card_lt_card hssub
        have h2:=hrem_other v hvs;omega
      have hM' : IsMatch (insert e Mrest):=by
        refine ⟨insert_subset he_av hMr_sub,fun e1 h1 e2 h2 hne=>?_⟩
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he_disj_Mr e2 h2'
        · exact (he_disj_Mr e1 h1').symm
        · exact hMr_match e1 h1' e2 h2' hne
      have hle:=hMr_max (insert e Mrest) hM'
      rw [card_insert_of_notMem henotMr] at hle;omega
private lemma staircase_matching_even (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (U : B13) (hUeven : U.card % 2=0) (hEU : ∀ e∈E,e⊆U)
    (r : ℕ) (f : Fin r→ Fin 13) (hfinj : Function.Injective f) (hfU : ∀ i,f i∈U)
    (hdeg : ∀ i : Fin r,i.1+1 < U.card→ i.1+1≤ (E.filter fun e=>f i∈e).card) :
    ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
      ∀ i : Fin r,∃ e∈M,f i∈e:=by
  have hr_le : r≤ U.card:=by
    have hsub : Finset.univ.image f⊆U:=image_subset_iff.mpr fun i _=>hfU i
    have hcard:=card_le_card hsub
    rw [card_image_of_injective _ hfinj,card_univ,Fintype.card_fin] at hcard
    exact hcard
  by_cases hlt : r < U.card
  · exact stM E hE2 r f hfinj fun i=>hdeg i (by omega)
  · have hreq : r=U.card:=by omega
    cases r with
    | zero =>
      exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
    | succ q =>
      let f' : Fin q→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
      have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M,hME,hMmatch,hMcov⟩ :=
        stM E hE2 q f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩ (show i.1+1 < U.card by have:=i.2;omega)
      have hM_sub_U : M.biUnion id⊆U:=biUnion_subset.mpr fun e he=>hEU e (hME he)
      have hpw : (M : Set B13).PairwiseDisjoint id:=fun e₁ h1 e₂ h2 hne=>hMmatch e₁ h1 e₂ h2 hne
      have hM_card : (M.biUnion id).card=2*M.card:=by
        rw [card_biUnion hpw]
        calc ∑ e∈M,e.card=∑ _e∈M,2:=sum_congr rfl fun e he=>hE2 e (hME he)
          _=2*M.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      have himg_sub : Finset.univ.image f'⊆M.biUnion id:=by
        intro v hv
        obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        obtain ⟨e,heM,hfe⟩:=hMcov i
        exact mem_biUnion.mpr ⟨e,heM,hfe⟩
      have hq_le : q≤ (M.biUnion id).card:=by
        have hc:=card_le_card himg_sub
        rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin] at hc
        exact hc
      have hle_U : (M.biUnion id).card≤ U.card:=card_le_card hM_sub_U
      have heq_card : (M.biUnion id).card=U.card:=by omega
      have heq_U : M.biUnion id=U:=eq_of_subset_of_card_le hM_sub_U (le_of_eq heq_card.symm)
      refine ⟨M,hME,hMmatch,fun i=>?_⟩
      have hmem : f i∈M.biUnion id:=heq_U.symm ▸ hfU i
      obtain ⟨e,heM,hfe⟩:=mem_biUnion.mp hmem
      exact ⟨e,heM,hfe⟩
private lemma exists_staircase_enum_even (At U : B13) (score : Fin 13→ ℕ)
    (hAtU : At⊆U) (hUeven : U.card % 2=0)
    (hcnt : ∀ b : ℕ,b+1 < U.card→ (At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=Finset.univ.image f∧
      ∀ i : Fin r,min (i.1+1) (U.card - 1)≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=exists_monotone_perm At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=Finset.univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card≤ U.card:=card_le_card hAtU
  have hstep : ∀ i : Fin At.card,i.1+1 < U.card→ i.1+1≤ score (f i):=fun i hiU=>by
    by_contra hlt
    have hle : score (f i)≤ i.1:=by omega
    let sub : B13:=(Finset.univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
    have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
      intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
    have hcard_sub : sub.card=i.1+1:=by
      rw [card_image_of_injective _ hf_inj]
      refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
        (fun _ _=>mem_univ _)
        (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
        (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
          mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
        (by rw [card_univ,Fintype.card_fin])
    have:=(card_le_card hsub_le).trans (hcnt i.1 hiU);omega
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_cases hiU : i.1+1 < U.card
  · have:=hstep i hiU;omega
  · have hi_eq : i.1+1=U.card:=by have:=i.2;omega
    have hU2 : 2≤ U.card:=by omega
    let i' : Fin At.card:=⟨U.card - 2,by have:=i.2;omega⟩
    have hle_i : i'≤ i:=show i'.1≤ i.1 by dsimp only [i'];omega
    have h1 : score (f i')≤ score (f i):=hmono i' i hle_i
    have h2 : i'.1+1≤ score (f i'):=hstep i' (by dsimp only [i'];omega)
    dsimp only [i'] at h1 h2;omega
private lemma bPDFE (L : Finset B13)
    {k m : ℕ} (S : Fin k→ B13)
    (cols : Fin m→ Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13→ ℕ)
    (A : Fin m→ B13)
    (hA_disj : ∀ t : Fin m,Disjoint (A t) (S (cols t)))
    (hneed : ∀ v : Fin 13,need v≤ (Finset.univ.filter fun t : Fin m=>v∈A t).card)
    (hstair : ∀ t : Fin m,∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧A t=Finset.univ.image f∧
      ∀ i : Fin r,
        (if (Finset.univ \ S (cols t)).card % 2=0
          then min (i.1+1) ((Finset.univ \ S (cols t)).card - 1)
          else i.1+1)+min
          (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧f i∉S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧f i∈A t').card) ≤
          ((L.filter fun e=>e.card=2∧f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k→ Finset B13,
      (∀ c,N0 c⊆L.filter fun e=>e.card=2)∧
      (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)∧
      (∀ c,∀ e∈N0 c,Disjoint e (S c))∧
      (∀ c₁ c₂,c₁≠c₂→ Disjoint (N0 c₁) (N0 c₂))∧
      (∀ c,(∀ i,cols i≠c)→ N0 c=∅)∧
      (∀ v : Fin 13,need v ≤
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card):=by
  let L2:=L.filter fun e=>e.card=2
  suffices hstep : ∀ (s : ℕ) (hs : s≤ m),
      ∃ M : Fin s→ Finset B13,
        (∀ i : Fin s,M i⊆L2)∧
        (∀ i : Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ i : Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩)))∧
        (∀ i j : Fin s,i≠j→ Disjoint (M i) (M j))∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card ≤
          ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion M).card) by
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=hstep m le_rfl
    let N0 : Fin k→ Finset B13:=fun c =>
      if h : ∃ i : Fin m,cols i=c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m,N0 (cols i)=M i:=fun i=>by
      have hex : ∃ j : Fin m,cols j=cols i:=⟨i,rfl⟩
      simp only [N0,dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0=Finset.univ.biUnion M:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨c,hc⟩;dsimp only [N0] at hc;split_ifs at hc with hex
        · exact ⟨hex.choose,hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i,hi⟩;exact ⟨cols i,by rw [hN0_eq i];exact hi⟩
    refine ⟨N0,?_,?_,?_,?_,?_,?_⟩
    · intro c;dsimp only [N0];split_ifs with hex;exact hsub hex.choose;exact empty_subset _
    · intro c;dsimp only [N0];split_ifs with hex;exact hmatch hex.choose;exact fun _ h=>absurd h (notMem_empty _)
    · intro c e he;dsimp only [N0] at he;split_ifs at he with hex
      · rw [← hex.choose_spec];exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne;dsimp only [N0];split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq=>hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro c hc;dsimp only [N0];rw [dif_neg (fun ⟨i,hi⟩=>hc i hi)]
    · intro v;rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m=>m≤ t'.1∧v∈A t').card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro t ht;have:=(mem_filter.mp ht).2.1;omega
      have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m=>0≤ t'.1∧v∈A t') =
        (Finset.univ.filter fun t' : Fin m=>v∈A t'):=by ext t';simp
    rw [hfilt];have:=hneed v;omega
  | succ s ih =>
    intro hsm
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
    let t : Fin m:=⟨s,hsm⟩
    let U : B13:=Finset.univ \ S (cols t)
    let usedE : Finset B13:=Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e)∩usedE).card
    let fut (v : Fin 13) : ℕ:=(Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t').card
    let Eavail : Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
    have hEavail2 : ∀ e∈Eavail,e.card=2:=fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e∈Eavail,e⊆U:=fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v≤ (Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')).card:=by
      intro v
      let Ev:=(L.filter fun e=>e.card=2∧v∈e)∩usedE
      let Tv:=Finset.univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')
      have hex_col : ∀ e∈Ev,∃ i : Fin s,e∈M i:=fun e he=>by
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp (mem_inter.mp he).2;exact ⟨i,hi⟩
      let g : B13→ Fin m:=fun e =>
        if h : e∈Ev then ⟨(hex_col e h).choose.1,by omega⟩ else t
      have hg_maps : ∀ e∈Ev,g e∈Tv:=fun e he=>by
        simp only [g,dif_pos he,Tv,mem_filter,mem_univ,true_and]
        refine ⟨(hex_col e he).choose.2,fun hvS=>?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec)
          (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev:=fun e₁ h1 e₂ h2 hge=>by
        dsimp only [g] at hge;rw [dif_pos (mem_coe.mp h1),dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose=(hex_col e₂ (mem_coe.mp h2)).choose :=
          Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj:=hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂
          (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2
          (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r,f,hfinj,hAf,hfdeg⟩:=hstair t
    have hfU : ∀ i : Fin r,f i∈U:=fun i =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (hA_disj t) (hAf ▸ mem_image_of_mem f (mem_univ i))⟩
    let Iact : Finset (Fin r):=Finset.univ.filter fun i : Fin r=>mdegPrev (f i)+fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r:=Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card→ Fin 13:=fun j=>f (emb j)
    have hfAct_inj : Function.Injective fAct:=hfinj.comp emb.injective
    have hfAct_U : ∀ j : Fin Iact.card,fAct j∈U:=fun j=>hfU (emb j)
    have hdeg_core : ∀ j : Fin Iact.card,
        (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) ≤
        (Eavail.filter fun e=>fAct j∈e).card:=by
      intro j
      have hmemI : emb j∈Iact:=orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j))+fut (f (emb j)) < need (f (emb j)):=(mem_filter.mp hmemI).2
      have hle_pf:=hmdeg_le_pf (f (emb j))
      have hdeg_all:=hfdeg (emb j)
      let v:=f (emb j)
      let AllAvail:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)⊆Eavail.filter fun e=>v∈e:=by
        intro e he
        obtain ⟨heA,henotU⟩:=mem_sdiff.mp he
        obtain ⟨he2v,hdj⟩:=mem_filter.mp heA
        obtain ⟨heL,hec2,hve⟩:=mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL,hec2⟩,
          fun hu=>henotU (mem_inter.mpr ⟨he2v,hu⟩)⟩,hdj⟩,hve⟩
      have hc1 : AllAvail.card≤ (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card+mdegPrev v:=by
        have hsu : AllAvail⊆(AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)) ∪
            ((L.filter fun e=>e.card=2∧v∈e)∩usedE):=fun e he=>by
          by_cases h : e∈(L.filter fun e=>e.card=2∧v∈e)∩usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card ≤
          (Eavail.filter fun e=>fAct j∈e).card:=by
        convert card_le_card hsub_av using 2
      change (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) +
        min _ (need v - 1 - fut v)≤ AllAvail.card at hdeg_all
      change mdegPrev v+fut v < need v at hact
      change mdegPrev v≤ _ at hle_pf
      omega
    have hj_le_emb : ∀ j : Fin Iact.card,j.1≤ (emb j).1:=by
      have hmono : ∀ n : ℕ,∀ (a : Fin Iact.card),a.1=n→ a.1≤ (emb a).1:=by
        intro n
        induction n with
        | zero=>intro a ha;omega
        | succ n ihn =>
          intro a ha
          let a' : Fin Iact.card:=⟨n,by omega⟩
          have h1:=ihn a' rfl
          have h2 : emb a' < emb a:=emb.strictMono (by change n < a.1;omega)
          change n≤ (emb a').1 at h1;change (emb a').1 < (emb a).1 at h2;omega
      exact fun j=>hmono j.1 j rfl
    have hex_Mnew : ∃ Mnew⊆Eavail,
        (∀ e₁∈Mnew,∀ e₂∈Mnew,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ j : Fin Iact.card,∃ e∈Mnew,fAct j∈e:=by
      by_cases hUeven : U.card % 2=0
      · refine staircase_matching_even Eavail hEavail2 U hUeven hEavailU Iact.card fAct hfAct_inj hfAct_U fun j hjU=>?_
        have h1:=hdeg_core j
        rw [if_pos hUeven] at h1
        have h2:=hj_le_emb j
        omega
      · refine stM Eavail hEavail2 Iact.card fAct hfAct_inj fun j=>?_
        have h1:=hdeg_core j
        rw [if_neg hUeven] at h1
        have h2:=hj_le_emb j
        omega
    obtain ⟨Mnew,hMnewE,hMnew_match,hMnew_cov⟩:=hex_Mnew
    let M' : Fin (s+1)→ Finset B13:=fun i =>
      if h : i.1 < s then M ⟨i.1,h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M'=usedE∪Mnew:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,usedE]
      constructor
      · rintro ⟨i,hi⟩;dsimp only [M'] at hi;split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1,h⟩,hi⟩
        · exact Or.inr hi
      · rintro (⟨i,hi⟩ | hi)
        · exact ⟨⟨i.1,by omega⟩,by simp [M',i.2,hi]⟩
        · exact ⟨⟨s,by omega⟩,by simp [M',hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE:=disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M',?_,?_,?_,?_,?_⟩
    · intro i;dsimp only [M'];split_ifs with h
      · exact hsub ⟨i.1,h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i;dsimp only [M'];split_ifs with h
      · exact hmatch ⟨i.1,h⟩
      · exact hMnew_match
    · intro i e he;dsimp only [M'] at he;split_ifs at he with h
      · exact hdisjS ⟨i.1,h⟩ e he
      · have hti : (⟨i.1,lt_of_lt_of_le i.2 hsm⟩ : Fin m)=t:=Fin.ext (by have:=i.2;change i.1=s;omega)
        rw [hti];exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij;dsimp only [M'];split_ifs with hi hj hj
      · exact hpdisj ⟨i.1,hi⟩ ⟨j.1,hj⟩ (fun h=>hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1,hi⟩,mem_univ _,h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1,hj⟩,mem_univ _,h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card =
          (if v∈A t then 1 else 0)+fut v:=by
        have hdisj_f : Disjoint (if v∈A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2=>?_
            rw [mem_singleton.mp h1] at h2;have:=(mem_filter.mp h2).2.1;omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t') =
            (if v∈A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          ext t';simp only [mem_filter,mem_univ,true_and,mem_union]
          by_cases ht' : t'=t
          · subst ht';split_ifs with hv <;> simp [t,hv]
          · have hne : t'.1≠s:=fun h=>ht' (Fin.ext h)
            split_ifs <;> simp [t,ht'] <;> omega
        rw [hun,card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev:=hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m=>s+1≤ t'.1∧v∈A t').card=fut v:=rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v≤ ((L.filter fun e=>e.card=2∧v∈e)∩(usedE∪Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v∈A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v+fut v < need v
        · obtain ⟨i,_,rfl⟩:=mem_image.mp (hAf ▸ hvA)
          have hiI : i∈Iact:=mem_filter.mpr ⟨mem_univ i,hact⟩
          have hex_j : ∃ j : Fin Iact.card,emb j=i:=by
            have:=Finset.range_orderEmbOfFin Iact rfl
            have hm : i∈Set.range emb:=by rw [this];exact hiI
            exact hm
          obtain ⟨j,hj⟩:=hex_j
          obtain ⟨e,heMnew,hve⟩:=hMnew_cov j
          dsimp only [fAct] at hve;rw [hj] at hve
          have heL2v : e∈L.filter fun e=>e.card=2∧f i∈e:=by
            have heL2:=(mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1,(mem_filter.mp heL2).2,hve⟩
          have he_not_prev : e∉(L.filter fun e=>e.card=2∧f i∈e)∩usedE:=fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e=>e.card=2∧f i∈e)∩usedE) ⊆
              (L.filter fun e=>e.card=2∧f i∈e)∩(usedE∪Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v,mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc:=card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i)+1≤ _ at hinc
          change need (f i) - fut (f i)≤ _
          change need (f i) - (1+fut (f i))≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0+fut v)≤ mdegPrev v at hcov_prev
        omega
private def ResEdge {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v∨0 < f v u
private def netFlow {N : ℕ} (f : Fin N→ Fin N→ ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N,(f x y : ℤ)) - (∑ y : Fin N,(f y x : ℤ))
private noncomputable def augOne {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) :
    Fin N→ Fin N→ ℕ :=
  if f u v < cap u v then
    fun a b=>if a=u∧b=v then f a b+1 else f a b
  else
    fun a b=>if a=v∧b=u then f a b - 1 else f a b
private lemma augOne_le {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (hcap : ∀ a b,f a b≤ cap a b)
    (u v : Fin N) (a b : Fin N) : augOne cap f u v a b≤ cap a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];split_ifs with h2
    · rcases h2 with ⟨rfl,rfl⟩;omega
    · exact hcap a b
  · rw [if_neg hlt];split_ifs
    · have:=hcap a b;omega
    · exact hcap a b
private lemma augOne_eq_other {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v a b : Fin N)
    (h1 : ¬ (a=u∧b=v)) (h2 : ¬ (a=v∧b=u)) :
    augOne cap f u v a b=f a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];rw [if_neg h1]
  · rw [if_neg hlt];rw [if_neg h2]
private lemma augOne_netFlow {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (huv : ResEdge cap f u v) (x : Fin N) :
    netFlow (augOne cap f u v) x =
      netFlow f x+(if x=u then (1 : ℤ) else 0) - (if x=v then (1 : ℤ) else 0):=by
  dsimp only [augOne,netFlow]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have hsum1 : ∑ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ))+(if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ)+(if x=u∧y=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ))+(if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ)+(if y=u∧x=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    rw [hsum1,hsum2];ring
  · rw [if_neg hlt]
    have hpos : 0 < f v u:=huv.resolve_left hlt
    have hsum1 : ∑ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ)) - (if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) - (if x=v∧y=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    have hsum2 : ∑ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ)) - (if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) - (if y=v∧x=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    rw [hsum1,hsum2];ring
private noncomputable def augPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) :
    List (Fin N)→ (Fin N→ Fin N→ ℕ)
  | []=>f
  | [_]=>f
  | u :: v :: rest=>augPath cap (augOne cap f u v) (v :: rest)
private def IsResPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) : List (Fin N)→ Prop
  | []=>False
  | [_]=>True
  | u :: v :: rest=>ResEdge cap f u v∧IsResPath cap f (v :: rest)
private lemma isResPath_augOne_tail {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (rest : List (Fin N)) (hnd : (u :: v :: rest).Nodup)
    (hp : IsResPath cap f (v :: rest)) :
    IsResPath cap (augOne cap f u v) (v :: rest):=by
  have hu_notin : u∉v :: rest:=(List.nodup_cons.mp hnd).1
  suffices h : ∀ (l : List (Fin N)),u∉l→ IsResPath cap f l→ IsResPath cap (augOne cap f u v) l from
    h (v :: rest) hu_notin hp
  intro l
  induction l with
  | nil=>intro _ h;exact h
  | cons a t ih =>
    cases t with
    | nil=>intro _ _;trivial
    | cons b t' =>
      intro hnu ⟨hab,hrest⟩
      have hau : a≠u:=fun h=>hnu (h ▸ List.mem_cons_self)
      have hbu : b≠u:=fun h=>hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have hab' : ResEdge cap (augOne cap f u v) a b:=by
        dsimp only [ResEdge] at hab ⊢
        rw [augOne_eq_other cap f u v a b (fun h=>hau h.1) (fun h=>hbu h.2),
            augOne_eq_other cap f u v b a (fun h=>hbu h.1) (fun h=>hau h.2)]
        exact hab
      exact ⟨hab',ih (fun h=>hnu (List.mem_cons_of_mem _ h)) hrest⟩
private lemma augPath_spec {N : ℕ} (cap : Fin N→ Fin N→ ℕ) :
    ∀ (p : List (Fin N)) (f : Fin N→ Fin N→ ℕ) (a b : Fin N),
      (∀ x y,f x y≤ cap x y) →
      p.Nodup→ IsResPath cap f p→ p.head?=some a→ p.getLast?=some b →
      (∀ x y,augPath cap f p x y≤ cap x y)∧
      ∀ x : Fin N,netFlow (augPath cap f p) x =
        netFlow f x+(if x=a then (1 : ℤ) else 0) - (if x=b then (1 : ℤ) else 0):=by
  intro p
  induction p with
  | nil=>intro _ _ _ _ _ hp;cases hp
  | cons u t ih =>
    cases t with
    | nil =>
      intro f a b hcap _ _ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      simp only [List.getLast?_singleton,Option.some.injEq] at hlt
      subst hhd;subst hlt
      exact ⟨hcap,fun x=>by dsimp only [augPath];ring⟩
    | cons v rest =>
      intro f a b hcap hnd ⟨huv,hrest⟩ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      subst hhd
      have hlt' : (v :: rest).getLast?=some b:=by simpa [List.getLast?_cons_cons] using hlt
      have hcap1:=augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup:=(List.nodup_cons.mp hnd).2
      have hrest1:=isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2,hnet2⟩:=ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2,fun x=>?_⟩
      dsimp only [augPath];rw [hnet2 x,augOne_netFlow cap f u v huv x];ring
private lemma exists_nodup_resPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (a b : Fin N)
    (hex : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some a∧p.getLast?=some b) :
    ∃ p : List (Fin N),p.Nodup∧IsResPath cap f p∧p.head?=some a∧p.getLast?=some b:=by
  have hexn : ∃ n : ℕ,∃ p : List (Fin N),p.length=n∧IsResPath cap f p∧
      p.head?=some a∧p.getLast?=some b :=
    let ⟨p,hp⟩:=hex;⟨p.length,p,rfl,hp⟩
  obtain ⟨p,hlen,hres,hhd,hlt⟩:=Nat.find_spec hexn
  refine ⟨p,?_,hres,hhd,hlt⟩
  by_contra hdup
  have hsplit : ∃ (l₁ l₂ l₃ : List (Fin N)) (x : Fin N),p=l₁ ++ x :: l₂ ++ x :: l₃:=by
    clear hlen hres hhd hlt hex hexn
    induction p with
    | nil=>exact absurd List.nodup_nil hdup
    | cons y ys ih =>
      rw [List.nodup_cons] at hdup;push Not at hdup
      by_cases hy : y∈ys
      · obtain ⟨l₂,l₃,rfl⟩:=List.append_of_mem hy;exact ⟨[],l₂,l₃,y,rfl⟩
      · obtain ⟨l₁,l₂,l₃,x,rfl⟩:=ih (hdup hy);exact ⟨y :: l₁,l₂,l₃,x,rfl⟩
  obtain ⟨l₁,l₂,l₃,x,rfl⟩:=hsplit
  let p':=l₁ ++ x :: l₃
  have hlen_lt : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length:=by
    simp only [p',List.length_append,List.length_cons];omega
  have hres_app : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ z :: v)→ IsResPath cap f (u ++ [z])∧IsResPath cap f (z :: v):=by
    intro u
    induction u with
    | nil=>intro v z h;exact ⟨trivial,h⟩
    | cons w ws ih =>
      intro v z h
      cases ws with
      | nil=>rcases h with ⟨hwz,hzv⟩;exact ⟨⟨hwz,trivial⟩,hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2,hrest⟩
        obtain ⟨h1,h2⟩:=ih v z hrest;exact ⟨⟨hww2,h1⟩,h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ [z])→ IsResPath cap f (z :: v)→ IsResPath cap f (u ++ z :: v):=by
    intro u
    induction u with
    | nil=>intro v z _ h;exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil=>rcases h1 with ⟨hwz,_⟩;exact ⟨hwz,h2⟩
      | cons w2 ws2=>rcases h1 with ⟨hww2,h1'⟩;exact ⟨hww2,ih v z h1' h2⟩
  have h12:=hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3:=(hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IsResPath cap f p':=hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head?=some a:=by
    cases l₁ with
    | nil=>simp only [p',List.nil_append,List.head?_cons] at hhd ⊢;exact hhd
    | cons w ws=>simp only [p',List.cons_append,List.head?_cons] at hhd ⊢;exact hhd
  have hlt' : p'.getLast?=some b:=by
    have hne1 : (x :: l₃)≠[]:=List.cons_ne_nil _ _
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast?=(x :: l₃).getLast?:=by
      rw [show l₁ ++ x :: l₂ ++ x :: l₃=(l₁ ++ x :: l₂) ++ x :: l₃ by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hne1]
    rw [List.getLast?_append_of_ne_nil _ hne1,← h1,hlt]
  have hmin:=Nat.find_min' hexn ⟨p',rfl,hres',hhd',hlt'⟩
  omega
private lemma ford_fulkerson_flow_or_cut {N : ℕ} (cap : Fin N→ Fin N→ ℕ)
    (src sink : Fin N) (hne : src≠sink) (T : ℕ) :
    (∃ f : Fin N→ Fin N→ ℕ,
      (∀ u v,f u v≤ cap u v)∧
      (∀ x,x≠src→ x≠sink→ netFlow f x=0)∧
      (T : ℤ)≤ netFlow f src)∨
    (∃ S : Finset (Fin N),src∈S∧sink∉S∧
      ∑ u∈S,∑ v∈Finset.univ \ S,cap u v < T):=by
  let Valid (f : Fin N→ Fin N→ ℕ) : Prop :=
    (∀ u v,f u v≤ cap u v)∧(∀ x,x≠src→ x≠sink→ netFlow f x=0)
  let M : ℕ:=∑ y : Fin N,cap src y
  have hval_le : ∀ f,Valid f→ netFlow f src≤ (M : ℤ):=fun f ⟨hcap,_⟩=>by
    have h1 : ∑ y : Fin N,(f src y : ℤ)≤ ∑ y : Fin N,(cap src y : ℤ) :=
      sum_le_sum fun y _=>Int.ofNat_le.mpr (hcap src y)
    have h2 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
    dsimp only [netFlow,M];push_cast;omega
  have h0 : Valid (fun _ _=>0) :=
    ⟨fun _ _=>Nat.zero_le _,fun _ _ _=>by simp [netFlow]⟩
  have hdef_ex : ∃ d : ℕ,∃ f,Valid f∧(M : ℤ) - netFlow f src=(d : ℤ) :=
    ⟨M,fun _ _=>0,h0,by simp [netFlow]⟩
  obtain ⟨f,hVf,hf_min⟩:=Nat.find_spec hdef_ex
  by_cases hreach : ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some sink
  · exfalso
    obtain ⟨p,hnd,hres,hhd,hlt⟩:=exists_nodup_resPath cap f src sink hreach
    obtain ⟨hcap',hnet'⟩:=augPath_spec cap p f src sink hVf.1 hnd hres hhd hlt
    have hVf' : Valid (augPath cap f p):=⟨hcap',fun x hxs hxt=>by
      rw [hnet' x,if_neg hxs,if_neg hxt,hVf.2 x hxs hxt];ring⟩
    have hsrc' : netFlow (augPath cap f p) src=netFlow f src+1:=by
      rw [hnet' src,if_pos rfl,if_neg hne];ring
    have hleM:=hval_le _ hVf'
    have hd'_eq : (M : ℤ) - netFlow (augPath cap f p) src=((Nat.find hdef_ex - 1 : ℕ) : ℤ):=by
      have hpos : 1≤ Nat.find hdef_ex:=by omega
      omega
    have hmin:=Nat.find_min' hdef_ex ⟨augPath cap f p,hVf',hd'_eq⟩
    omega
  · let S : Finset (Fin N):=Finset.univ.filter fun x =>
      ∃ p : List (Fin N),IsResPath cap f p∧p.head?=some src∧p.getLast?=some x
    have hsrcS : src∈S:=mem_filter.mpr ⟨mem_univ _,[src],trivial,rfl,rfl⟩
    have hsinkS : sink∉S:=fun hs=>hreach (mem_filter.mp hs).2
    have hcut_eq : ∀ u∈S,∀ v∈Finset.univ \ S,f u v=cap u v∧f v u=0:=fun u hu v hv=>by
      have hv_not : v∉S:=(mem_sdiff.mp hv).2
      have hno : ¬ ResEdge cap f u v:=fun huv=>by
        obtain ⟨p,hres,hhd,hlt⟩:=(mem_filter.mp hu).2
        have hres_ext : ∀ (l : List (Fin N)),IsResPath cap f l→ l.getLast?=some u →
            IsResPath cap f (l ++ [v]):=by
          intro l
          induction l with
          | nil=>intro h;cases h
          | cons a t ih =>
            cases t with
            | nil =>
              intro _ hl;simp only [List.getLast?_singleton,Option.some.injEq] at hl
              subst hl;exact ⟨huv,trivial⟩
            | cons b t' =>
              intro ⟨hab,ht⟩ hl
              exact ⟨hab,ih ht (by simpa [List.getLast?_cons_cons] using hl)⟩
        have hhd_ext : (p ++ [v]).head?=some src:=by
          cases p with
          | nil=>cases hres
          | cons a t=>simpa using hhd
        have hlt_ext : (p ++ [v]).getLast?=some v:=by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)];rfl
        exact hv_not (mem_filter.mpr ⟨mem_univ _,p ++ [v],hres_ext p hres hlt,hhd_ext,hlt_ext⟩)
      dsimp only [ResEdge] at hno;push Not at hno
      have hle:=hVf.1 u v;omega
    have hsum_lhs : ∑ x∈S,netFlow f x=netFlow f src:=by
      rw [← add_sum_erase S (netFlow f) hsrcS]
      have h0s : ∑ x∈S.erase src,netFlow f x=0 :=
        sum_eq_zero fun x hx=>hVf.2 x (mem_erase.mp hx).1 (fun h=>hsinkS (h ▸ (mem_erase.mp hx).2))
      rw [h0s,add_zero]
    have hsum_rhs : ∑ x∈S,netFlow f x =
        ∑ u∈S,∑ v∈Finset.univ \ S,(cap u v : ℤ):=by
      have h1 : ∑ x∈S,netFlow f x =
          (∑ x∈S,∑ y∈S,(f x y : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ)) -
          (∑ x∈S,∑ y∈S,(f y x : ℤ)+∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)):=by
        dsimp only [netFlow];rw [sum_sub_distrib];congr 1
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
      have hswap : ∑ x∈S,∑ y∈S,(f y x : ℤ)=∑ x∈S,∑ y∈S,(f x y : ℤ):=Finset.sum_comm
      rw [h1,hswap]
      have hzero : ∑ x∈S,∑ y∈Finset.univ \ S,(f y x : ℤ)=0 :=
        sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>by rw [(hcut_eq x hx y hy).2];rfl
      have hcap_s : ∑ x∈S,∑ y∈Finset.univ \ S,(f x y : ℤ) =
          ∑ x∈S,∑ y∈Finset.univ \ S,(cap x y : ℤ) :=
        sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>by rw [(hcut_eq x hx y hy).1]
      rw [hzero,hcap_s];ring
    by_cases hT : (T : ℤ)≤ netFlow f src
    · exact Or.inl ⟨f,hVf.1,hVf.2,hT⟩
    · refine Or.inr ⟨S,hsrcS,hsinkS,?_⟩
      have hcast : ((∑ u∈S,∑ v∈Finset.univ \ S,cap u v : ℕ) : ℤ)=netFlow f src:=by
        push_cast;rw [← hsum_rhs,hsum_lhs]
      omega
private def cumCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) : ℕ :=
  b+if 0 < evenFree c∧evenFree c≤ b then 1 else 0
private def sinkCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (k : Fin 13) : ℕ :=
  if 0 < evenFree c∧k.1+1=evenFree c then 2 else 1
private lemma sum_sinkCap_eq_cumCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) (hb : b≤ 13) :
    ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCap evenFree c k=cumCap evenFree c b:=by
  let F:=Finset.univ.filter fun k : Fin 13=>k.1 < b
  have hFcard : F.card=b:=by
    rw [← card_image_of_injective _ Fin.val_injective]
    have heq : F.image Fin.val=Finset.range b:=by
      ext n;simp only [F,mem_image,mem_filter,mem_univ,true_and,mem_range]
      exact ⟨fun ⟨k,hk,hkn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
    rw [heq,card_range]
  have h1 : ∀ k∈F,sinkCap evenFree c k=1+if 0 < evenFree c∧k.1+1=evenFree c then 1 else 0:=fun k _=>by
    dsimp only [sinkCap];split_ifs <;> omega
  rw [sum_congr rfl h1,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hFcard]
  dsimp only [cumCap];congr 1
  by_cases h : 0 < evenFree c∧evenFree c≤ b
  · rw [if_pos h]
    let k0 : Fin 13:=⟨evenFree c - 1,by omega⟩
    have hk0F : k0∈F:=mem_filter.mpr ⟨mem_univ _,by dsimp only [k0];omega⟩
    rw [← add_sum_erase F _ hk0F]
    have h0 : ∑ k∈F.erase k0,(if 0 < evenFree c∧k.1+1=evenFree c then 1 else 0)=0 :=
      sum_eq_zero fun k hk=>by
        rw [if_neg];rintro ⟨_,heq⟩
        exact (mem_erase.mp hk).1 (Fin.ext (by dsimp only [k0];omega))
    rw [h0,add_zero,if_pos ⟨h.1,by dsimp only [k0];omega⟩]
  · rw [if_neg h]
    exact sum_eq_zero fun k hk=>by
      have hkb : k.1 < b:=(mem_filter.mp hk).2
      rw [if_neg];rintro ⟨hpos,heq⟩;exact h ⟨hpos,by omega⟩
set_option maxHeartbeats 800000 in
private lemma exists_static_staircase_pairgroup_schedule {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (hcut : ∀ b : Fin m→ ℕ,(∀ c,b c≤ 13) →
      ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,cumCap evenFree c (b c)) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  let N:=28+13*m
  let src : Fin N:=⟨0,by omega⟩
  let sink : Fin N:=⟨1,by omega⟩
  let vNode (v : Fin 13) : Fin N:=⟨2+v.1,by omega⟩
  let gNode (v : Fin 13) : Fin N:=⟨15+v.1,by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N:=⟨28+13*c.1+k.1,by
    have:=c.2;have:=k.2;dsimp only [N];nlinarith⟩
  let T : ℕ:=∑ v : Fin 13,need v
  let cap' : Fin N→ Fin N→ ℕ:=fun x y =>
    if h0 : x.1=0∧2≤ y.1∧y.1 < 15 then
      need ⟨y.1 - 2,by have:=h0.2.2;omega⟩
    else if hvg : 2≤ x.1∧x.1 < 15∧y.1=x.1+13 then
      1
    else if h1 : 2≤ x.1∧x.1 < 15∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 2,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h1.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∉pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if h2 : 15≤ x.1∧x.1 < 28∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 15,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h2.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∈pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if 28≤ x.1∧28≤ y.1∧(x.1 - 28) / 13=(y.1 - 28) / 13∧x.1=y.1+1 then
      T+1
    else if hcs : 28≤ x.1∧y.1=1 then
      let c : Fin m:=⟨(x.1 - 28) / 13,by
        have hx:=x.2;have hx28:=hcs.1;dsimp only [N] at hx
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : Fin 13:=⟨(x.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩
      sinkCap evenFree c k
    else 0
  have hcap_src_v : ∀ v : Fin 13,cap' src (vNode v)=need v:=fun v=>by
    dsimp only [cap',src,vNode];rw [dif_pos (by omega)];congr 1;apply Fin.ext;simp
  have hcap_src_other : ∀ y : Fin N,(∀ v : Fin 13,y≠vNode v)→ cap' src y=0:=fun y hy=>by
    dsimp only [cap',src]
    by_cases h0 : 0=0∧2≤ y.1∧y.1 < 15
    · exfalso;exact hy ⟨y.1 - 2,by omega⟩ (Fin.ext (by dsimp only [vNode];omega))
    · rw [dif_neg h0,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  have hcap_vg : ∀ v : Fin 13,cap' (vNode v) (gNode v)=1:=fun v=>by
    dsimp only [cap',vNode,gNode];rw [dif_neg (by omega),dif_pos (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) =
        if c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',vNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2+v.1 - 2,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_gc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (gNode v) (cNode c k) =
        if c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',gNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨15+v.1 - 15,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
      cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩)=T+1:=fun c k hk=>by
    dsimp only [cap',cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_pos]
    have h1 : (28+13*c.1+(k+1) - 28) / 13=c.1:=by
      have : 28+13*c.1+(k+1) - 28=(k+1)+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk,zero_add]
    have h2 : (28+13*c.1+k - 28) / 13=c.1:=by
      have : 28+13*c.1+k - 28=k+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    exact ⟨by omega,by omega,h1.trans h2.symm,by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13),cap' (cNode c k) sink=sinkCap evenFree c k:=fun c k=>by
    dsimp only [cap',cNode,sink]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    have hk_eq : (⟨(28+13*c.1+k.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩ : Fin 13)=k:=Fin.ext hmod
    simp only [hc_eq,hk_eq]
  have hvNode_inj : Function.Injective vNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [vNode] at this;omega)
  have hgNode_inj : Function.Injective gNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [gNode] at this;omega)
  have hcNode_inj : ∀ c1 k1 c2 k2,cNode c1 k1=cNode c2 k2→ c1=c2∧k1=k2:=fun c1 k1 c2 k2 h=>by
    have hv:=congrArg Fin.val h;dsimp only [cNode] at hv
    have h1 : 13*c1.1+k1.1=13*c2.1+k2.1:=by omega
    have hc : c1.1=c2.1:=by
      have:=congrArg (· / 13) h1
      rw [show 13*c1.1+k1.1=k1.1+13*c1.1 by omega,
          show 13*c2.1+k2.1=k2.1+13*c2.1 by omega,
          Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k1.2,Nat.div_eq_of_lt k2.2] at this;omega
    exact ⟨Fin.ext hc,Fin.ext (by omega)⟩
  have hne_ss : src≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [src,sink] at this;omega
  rcases ford_fulkerson_flow_or_cut cap' src sink hne_ss T with ⟨f,hf_cap,hf_cons,hf_val⟩ | ⟨S,hsrcS,hsinkS,hcut_lt⟩
  ·
    have hsum_src : ∑ y : Fin N,cap' src y=T:=by
      let Vset : Finset (Fin N):=Finset.univ.image vNode
      rw [← sum_subset (subset_univ Vset) (fun y _ hy=>hcap_src_other y fun v hv=>hy (mem_image.mpr ⟨v,mem_univ v,hv.symm⟩))]
      rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
      exact sum_congr rfl fun v _=>hcap_src_v v
    have hsrc_f : ∀ v : Fin 13,f src (vNode v)=need v:=fun v=>by
      have h1 : ∑ y : Fin N,f src y≤ T:=(sum_le_sum fun y _=>hf_cap src y).trans hsum_src.le
      have h2 : (T : ℤ)≤ ∑ y : Fin N,(f src y : ℤ):=by
        have h3 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
        dsimp only [netFlow] at hf_val;omega
      have hsum_eq : ∑ y : Fin N,f src y=∑ y : Fin N,cap' src y:=by
        have h2' : T≤ ∑ y : Fin N,f src y:=by exact_mod_cast h2
        omega
      by_contra hne
      have hlt : f src (vNode v) < cap' src (vNode v):=by
        have:=hf_cap src (vNode v);rw [hcap_src_v v] at this ⊢;omega
      have hstrict : ∑ y : Fin N,f src y < ∑ y : Fin N,cap' src y :=
        sum_lt_sum (fun y _=>hf_cap src y) ⟨vNode v,mem_univ _,hlt⟩
      omega
    have hvin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠src→ f x (vNode v)=0:=fun v x hxs=>by
      have hc0 : cap' x (vNode v)=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · exfalso;exact hxs (Fin.ext h1.1)
        all_goals omega
      have:=hf_cap x (vNode v);omega
    have hgin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠vNode v→ f x (gNode v)=0:=fun v x hxv=>by
      have hc0 : cap' x (gNode v)=0:=by
        dsimp only [cap',gNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hxv (Fin.ext (by dsimp only [vNode];omega))
        all_goals omega
      have:=hf_cap x (gNode v);omega
    have hvout_zero : ∀ v : Fin 13,∀ y : Fin N,y≠gNode v→ y.1 < 28→ f (vNode v) y=0:=fun v y hyg hy=>by
      have hc0 : cap' (vNode v) y=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hyg (Fin.ext (by dsimp only [gNode];omega))
        all_goals omega
      have:=hf_cap (vNode v) y;omega
    have hgout_zero : ∀ v : Fin 13,∀ y : Fin N,y.1 < 28→ f (gNode v) y=0:=fun v y hy=>by
      have hc0 : cap' (gNode v) y=0:=by dsimp only [cap',gNode];split_ifs <;> omega
      have:=hf_cap (gNode v) y;omega
    let SchV (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (vNode v) (cNode c k)=1
    let SchG (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m=>∃ k : Fin 13,f (gNode v) (cNode c k)=1
    let Sch (v : Fin 13) : Finset (Fin m):=SchV v∪SchG v
    have hf_vc_le1 : ∀ v c k,f (vNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this <;> omega
    have hf_gc_le1 : ∀ v c k,f (gNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k,f (vNode v) (cNode c k)=1 →
        c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hf_gc_uniq : ∀ v c k,f (gNode v) (cNode c k)=1 →
        c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hdisj_VG : ∀ v,Disjoint (SchV v) (SchG v):=fun v=>disjoint_left.mpr fun c h1 h2=>by
      obtain ⟨k1,hk1⟩:=(mem_filter.mp h1).2
      obtain ⟨k2,hk2⟩:=(mem_filter.mp h2).2
      exact (hf_vc_uniq v c k1 hk1).1 (hf_gc_uniq v c k2 hk2).1
    have hSch_disj : ∀ v,Disjoint (Sch v) (forb v):=fun v=>disjoint_left.mpr fun c hc=>by
      rcases mem_union.mp hc with h1 | h2
      · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact (hf_vc_uniq v c k hk).2.1
      · obtain ⟨k,hk⟩:=(mem_filter.mp h2).2;exact (hf_gc_uniq v c k hk).2.1
    have hSch_inter_pair : ∀ v,Sch v∩pairG v=SchG v:=fun v=>by
      ext c;simp only [Sch,mem_inter,mem_union]
      constructor
      · rintro ⟨h1 | h2,hp⟩
        · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact absurd hp (hf_vc_uniq v c k hk).1
        · exact h2
      · intro h2;obtain ⟨k,hk⟩:=(mem_filter.mp h2).2
        exact ⟨Or.inr h2,(hf_gc_uniq v c k hk).1⟩
    let Cset : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m=>Finset.univ.image (cNode c)
    have hCset_mem : ∀ y : Fin N,28≤ y.1→ y∈Cset:=fun y hy =>
      mem_biUnion.mpr ⟨⟨(y.1 - 28) / 13,by
          have:=y.2;dsimp only [N] at this;exact Nat.div_lt_of_lt_mul (by omega)⟩,
        mem_univ _,mem_image.mpr ⟨⟨(y.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩,mem_univ _,
        Fin.ext (by dsimp only [cNode];have:=Nat.div_add_mod (y.1 - 28) 13;omega)⟩⟩
    have hCset_disj : ∀ c1 c2 : Fin m,c1≠c2 →
        Disjoint (Finset.univ.image (cNode c1)) (Finset.univ.image (cNode c2)):=fun c1 c2 hne =>
      disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm
    have hG_eq_fvg : ∀ v : Fin 13,(SchG v).card=f (vNode v) (gNode v):=fun v=>by
      have hg_ne1 : gNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,src] at this;omega
      have hg_ne2 : gNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,sink] at this;omega
      have hcons:=hf_cons (gNode v) hg_ne1 hg_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (gNode v)=f (vNode v) (gNode v):=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (gNode v)) (mem_univ (vNode v))]
        have h0 : ∑ y∈Finset.univ.erase (vNode v),f y (gNode v)=0 :=
          sum_eq_zero fun y hy=>hgin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hout : ∑ y : Fin N,f (gNode v) y=(SchG v).card:=by
        rw [← sum_subset (subset_univ Cset) (fun y _ hy=>hgout_zero v y (by
          by_contra hge;push Not at hge;exact hy (hCset_mem y hge)))]
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (gNode v) y =
            if c∈SchG v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchG v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (gNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (gNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_gc_le1 v c k;by_contra hnz
                have h1 : f (gNode v) (cNode c k)=1:=by omega
                have:=(hf_gc_uniq v c k h1).2.2.2;have:=(hf_gc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_gc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (gNode v) y=∑ y : Fin N,f y (gNode v):=by
        have h1 : ((∑ y : Fin N,f (gNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (gNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      omega
    have hSch_pair : ∀ v : Fin 13,(Sch v∩pairG v).card≤ 1:=fun v=>by
      rw [hSch_inter_pair v,hG_eq_fvg v]
      have:=hf_cap (vNode v) (gNode v);rw [hcap_vg v] at this;exact this
    have hSch_card : ∀ v : Fin 13,(Sch v).card=need v:=fun v=>by
      have hv_ne1 : vNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,src] at this;omega
      have hv_ne2 : vNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,sink] at this;omega
      have hcons:=hf_cons (vNode v) hv_ne1 hv_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N,f y (vNode v)=need v:=by
        rw [← add_sum_erase Finset.univ (fun y=>f y (vNode v)) (mem_univ src),hsrc_f v]
        have h0 : ∑ y∈Finset.univ.erase src,f y (vNode v)=0 :=
          sum_eq_zero fun y hy=>hvin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hg_not_C : gNode v∉Cset:=fun h=>by
        obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
        have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
      have hout : ∑ y : Fin N,f (vNode v) y=(SchV v).card+f (vNode v) (gNode v):=by
        let Uv : Finset (Fin N):=insert (gNode v) Cset
        rw [← sum_subset (subset_univ Uv) (fun y _ hy=>hvout_zero v y
          (fun h=>hy (h ▸ mem_insert_self _ _))
          (by by_contra hge;push Not at hge;exact hy (mem_insert_of_mem (hCset_mem y hge))))]
        rw [sum_insert hg_not_C,add_comm]
        congr 1
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈Finset.univ.image (cNode c),f (vNode v) y =
            if c∈SchV v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchV v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k=>f (vNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈Finset.univ.erase k0,f (vNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_vc_le1 v c k;by_contra hnz
                have h1 : f (vNode v) (cNode c k)=1:=by omega
                have:=(hf_vc_uniq v c k h1).2.2.2;have:=(hf_vc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_vc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (vNode v) y=∑ y : Fin N,f y (vNode v):=by
        have h1 : ((∑ y : Fin N,f (vNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (vNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      rw [card_union_of_disjoint (hdisj_VG v),hG_eq_fvg v];omega
    have hstair : ∀ c : Fin m,∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b:=by
      intro c b
      by_cases hb13 : 13≤ b
      · have hle13 : ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card≤ 13 :=
          (card_le_univ _).trans (by rw [Fintype.card_fin])
        dsimp only [cumCap];omega
      · let B : Finset (Fin N):=(Finset.univ.filter fun k : Fin 13=>k.1 < b).image (cNode c)
        have hB_cons : ∑ x∈B,netFlow f x=0:=sum_eq_zero fun x hx=>by
          obtain ⟨k,_,rfl⟩:=mem_image.mp hx
          exact hf_cons (cNode c k)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,src] at this;omega)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,sink] at this;omega)
        have hB_bal : ∑ x∈B,∑ y∈Finset.univ \ B,f x y=∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          have h1 : (0 : ℤ)=(∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
              (∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
            rw [← hB_cons]
            have hsp : ∑ x∈B,netFlow f x =
                (∑ x∈B,∑ y∈B,(f x y : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f x y : ℤ)) -
                (∑ x∈B,∑ y∈B,(f y x : ℤ)+∑ x∈B,∑ y∈Finset.univ \ B,(f y x : ℤ)):=by
              dsimp only [netFlow];rw [sum_sub_distrib];congr 1
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
            have hsw : ∑ x∈B,∑ y∈B,(f y x : ℤ)=∑ x∈B,∑ y∈B,(f x y : ℤ):=Finset.sum_comm
            rw [hsp,hsw];ring
          have h2 : ((∑ x∈B,∑ y∈Finset.univ \ B,f x y : ℕ) : ℤ) =
              ((∑ x∈B,∑ y∈Finset.univ \ B,f y x : ℕ) : ℤ):=by push_cast;omega
          exact_mod_cast h2
        have hBout_le : ∑ x∈B,∑ y∈Finset.univ \ B,f x y≤ cumCap evenFree c b:=by
          have hper_x : ∀ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),
              ∑ y∈Finset.univ \ B,f (cNode c k) y≤ sinkCap evenFree c k:=fun k hk=>by
            have hkb : k.1 < b:=(mem_filter.mp hk).2
            have hsink_in : sink∈Finset.univ \ B:=mem_sdiff.mpr ⟨mem_univ _,fun hs=>by
              obtain ⟨k',_,heq⟩:=mem_image.mp hs
              have:=congrArg Fin.val heq;dsimp only [cNode,sink] at this;omega⟩
            rw [← add_sum_erase _ _ hsink_in]
            have h0 : ∑ y∈(Finset.univ \ B).erase sink,f (cNode c k) y=0 :=
              sum_eq_zero fun y hy=>by
                have hy_ns : y≠sink:=(mem_erase.mp hy).1
                have hy_nB : y∉B:=(mem_sdiff.mp (mem_erase.mp hy).2).2
                have hc0 : cap' (cNode c k) y=0:=by
                  dsimp only [cap',cNode]
                  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
                      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
                      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
                    have hy28 : 28≤ y.1:=h3.2.1
                    have hydiv : (y.1 - 28) / 13=c.1:=h3.2.2.1.symm.trans hdiv
                    have hysucc : 28+13*c.1+k.1=y.1+1:=h3.2.2.2
                    have hymod:=Nat.div_add_mod (y.1 - 28) 13
                    have hk_pos : 0 < k.1:=by omega
                    exact hy_nB (mem_image.mpr ⟨⟨k.1 - 1,by omega⟩,
                      mem_filter.mpr ⟨mem_univ _,by show k.1 - 1 < b;omega⟩,
                      Fin.ext (by dsimp only [cNode];omega)⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have:=hf_cap (cNode c k) y;omega
            rw [h0,add_zero]
            have:=hf_cap (cNode c k) sink;rw [hcap_csink] at this;exact this
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          calc ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),∑ y∈Finset.univ \ B,f (cNode c k) y
              ≤ ∑ k∈Finset.univ.filter (fun k : Fin 13=>k.1 < b),sinkCap evenFree c k:=sum_le_sum hper_x
            _=cumCap evenFree c b:=sum_sinkCap_eq_cumCap evenFree c b (by omega)
        let Good:=(Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b
        let GoodV:=Good.filter fun v=>c∈SchV v
        let GoodG:=Good.filter fun v=>c∈SchG v
        have hdisj_gvg : Disjoint GoodV GoodG:=disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hdisj_VG v) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hunion_gvg : GoodV∪GoodG=Good:=by
          ext v;simp only [GoodV,GoodG,mem_union,mem_filter]
          constructor
          · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
          · intro h
            rcases mem_union.mp (mem_filter.mp (mem_filter.mp h).1).2 with h1 | h2
            · exact Or.inl ⟨h,h1⟩
            · exact Or.inr ⟨h,h2⟩
        have hBin_ge : Good.card≤ ∑ x∈B,∑ y∈Finset.univ \ B,f y x:=by
          rw [Finset.sum_comm,← hunion_gvg,card_union_of_disjoint hdisj_gvg]
          have hsubV : GoodV.image vNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega⟩
          have hsubG : GoodG.image gNode⊆Finset.univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega⟩
          have hdisj_img : Disjoint (GoodV.image vNode) (GoodG.image gNode) :=
            disjoint_left.mpr fun y h1 h2=>by
              obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
              have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
          have h1 : (∑ y∈GoodV.image vNode,∑ x∈B,f y x)+(∑ y∈GoodG.image gNode,∑ x∈B,f y x) ≤
              ∑ y∈Finset.univ \ B,∑ x∈B,f y x:=by
            rw [← sum_union hdisj_img]
            exact sum_le_sum_of_subset (union_subset hsubV hsubG)
          have h2V : GoodV.card≤ ∑ y∈GoodV.image vNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
            calc GoodV.card=∑ _v∈GoodV,1:=by simp
              _≤ ∑ v∈GoodV,∑ x∈B,f (vNode v) x:=sum_le_sum fun v hv=>by
                have hscb : sc v c≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_vc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (vNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (vNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          have h2G : GoodG.card≤ ∑ y∈GoodG.image gNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hgNode_inj h)]
            calc GoodG.card=∑ _v∈GoodG,1:=by simp
              _≤ ∑ v∈GoodG,∑ x∈B,f (gNode v) x:=sum_le_sum fun v hv=>by
                have hscb : sc v c≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_gc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (gNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (gNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          omega
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch,hSch_card,hSch_disj,hSch_pair,hstair⟩
  ·
    exfalso
    have hdown : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
        cNode c ⟨k+1,hk⟩∈S→ cNode c ⟨k,by omega⟩∈S:=fun c k hk hmem=>by
      by_contra hnot
      have hcross : T+1≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
        calc T+1=cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩):=(hcap_chain c k hk).symm
          _≤ ∑ v∈Finset.univ \ S,cap' (cNode c ⟨k+1,hk⟩) v :=
              single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hnot⟩)
          _≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v :=
              single_le_sum (f:=fun u=>∑ v∈Finset.univ \ S,cap' u v) (fun _ _=>Nat.zero_le _) hmem
      omega
    have hprefix : ∀ (c : Fin m) (k1 k2 : Fin 13),k1.1≤ k2.1→ cNode c k2∈S→ cNode c k1∈S:=by
      intro c k1 k2 hle h2
      obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hle
      induction d generalizing k1 k2 with
      | zero=>have : k1=k2:=Fin.ext (by omega);subst this;exact h2
      | succ d ih =>
        have hk' : k1.1+d+1 < 13:=by omega
        have hstep : cNode c ⟨k1.1+d,by omega⟩∈S :=
          hdown c (k1.1+d) hk' (by convert h2 using 2;apply Fin.ext;simp;omega)
        exact ih k1 ⟨k1.1+d,by omega⟩ (by simp) hstep (by simp)
    let b (c : Fin m) : ℕ:=(Finset.univ.filter fun k : Fin 13=>cNode c k∈S).card
    have hb_le13 : ∀ c,b c≤ 13:=fun c=>(card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb_iff : ∀ (c : Fin m) (k : Fin 13),cNode c k∈S↔ k.1 < b c:=fun c k=>by
      constructor
      · intro hmem
        have hsub : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1) ⊆
            Finset.univ.filter fun j : Fin 13=>cNode c j∈S:=fun j hj =>
          mem_filter.mpr ⟨mem_univ _,hprefix c j k (mem_filter.mp hj).2 hmem⟩
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).card=k.1+1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1≤ k.1).image Fin.val=Finset.range (k.1+1):=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,by simp;omega,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b];omega
      · intro hlt
        by_contra hnot
        have hsub : (Finset.univ.filter fun j : Fin 13=>cNode c j∈S) ⊆
            Finset.univ.filter fun j : Fin 13=>j.1 < k.1:=fun j hj=>by
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          by_contra hge
          exact hnot (hprefix c k j (by omega) (mem_filter.mp hj).2)
        have hcard : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).card=k.1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13=>j.1 < k.1).image Fin.val=Finset.range k.1:=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b] at hlt;omega
    let X : Finset (Fin 13):=Finset.univ.filter fun v : Fin 13=>vNode v∈S
    let XG : Finset (Fin 13):=X.filter fun v : Fin 13=>gNode v∈S
    let S_src : Finset (Fin N):={src}
    let S_v : Finset (Fin N):=X.image vNode
    let S_g : Finset (Fin N):=XG.image gNode
    let S_c : Finset (Fin N):=Finset.univ.biUnion fun c : Fin m =>
      (Finset.univ.filter fun k : Fin 13=>cNode c k∈S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,vNode] at this;omega
    have hdisj_sg : Disjoint S_src S_g:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,gNode] at this;omega
    have hdisj_sc : Disjoint S_src S_c:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [src,cNode] at this;omega
    have hdisj_vg : Disjoint S_v S_g:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
      have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
    have hdisj_vc : Disjoint S_v S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega
    have hdisj_gc : Disjoint S_g S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
    have hsubS : S_src∪S_v∪S_g∪S_c⊆S :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (biUnion_subset.mpr fun c _ x hx=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u∈S_src,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_v,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_g,∑ v∈Finset.univ \ S,cap' u v) +
        (∑ u∈S_c,∑ v∈Finset.univ \ S,cap' u v)≤ ∑ u∈S,∑ v∈Finset.univ \ S,cap' u v:=by
      rw [← sum_union hdisj_sv,← sum_union (disjoint_union_left.mpr ⟨hdisj_sg,hdisj_vg⟩),
          ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sc,hdisj_vc⟩,hdisj_gc⟩)]
      exact sum_le_sum_of_subset hsubS
    have hT1 : ∑ v∈Finset.univ \ X,need v≤ ∑ u∈S_src,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_singleton]
      have hsub : (Finset.univ \ X).image vNode⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _,fun hs=>(mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
      calc ∑ v∈Finset.univ \ X,need v
          = ∑ y∈(Finset.univ \ X).image vNode,cap' src y:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)];exact sum_congr rfl fun v _=>(hcap_src_v v).symm
        _≤ ∑ y∈Finset.univ \ S,cap' src y:=sum_le_sum_of_subset hsub
    have hT2 : ∑ v∈X,
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card) ≤
        (∑ u∈S_v,∑ y∈Finset.univ \ S,cap' u y)+(∑ u∈S_g,∑ y∈Finset.univ \ S,cap' u y):=by
      rw [sum_image (fun a _ b _ h=>hvNode_inj h),sum_image (fun a _ b _ h=>hgNode_inj h)]
      have hXg_rewrite : ∑ v∈XG,∑ y∈Finset.univ \ S,cap' (gNode v) y =
          ∑ v∈X,if gNode v∈S then ∑ y∈Finset.univ \ S,cap' (gNode v) y else 0:=by
        dsimp only [XG];rw [sum_filter]
      rw [hXg_rewrite,← sum_add_distrib]
      refine sum_le_sum fun v _=>?_
      let Cv0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let Cv1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1≤ sc v c then cNode c ⟨min 13 (sc v c) - 1,by omega⟩ else src
      have hfk_inj0 : Set.InjOn f_k (Cv0 : Set (Fin m)):=fun c1 h1 c2 h2 heq=>by
        have h1' : 1≤ sc v c1:=by have:=(mem_filter.mp (mem_coe.mp h1)).2.2.2;omega
        have h2' : 1≤ sc v c2:=by have:=(mem_filter.mp (mem_coe.mp h2)).2.2.2;omega
        dsimp only [f_k] at heq;rw [dif_pos h1',dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub0 : Cv0.image f_k⊆Finset.univ \ S:=fun y hy=>by
        obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
        have hlt:=(mem_filter.mp hc).2.2.2
        have h1 : 1≤ sc v c:=by omega
        dsimp only [f_k];rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
        have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
        simp at this;omega
      have hV0_le : Cv0.card≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
        rw [← card_image_of_injOn hfk_inj0]
        calc (Cv0.image f_k).card=∑ _y∈Cv0.image f_k,1:=by simp
          _≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=sum_le_sum fun y hy=>by
              obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
              have ⟨hnp,hnf,hlt⟩:=(mem_filter.mp hc).2
              have h1 : 1≤ sc v c:=by omega
              dsimp only [f_k];rw [dif_pos h1,hcap_vc,if_pos ⟨hnp,hnf,h1,by simp;omega⟩]
      by_cases hgS : gNode v∈S
      · rw [if_pos hgS]
        have hv_part : Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y :=
          hV0_le.trans (sum_le_sum_of_subset hfk_sub0)
        have hg_part : min 1 Cv1.card≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
          by_cases hne1 : Cv1.Nonempty
          · obtain ⟨c,hc⟩:=hne1
            have ⟨hp,hnf,hlt⟩:=(mem_filter.mp hc).2
            have h1 : 1≤ sc v c:=by omega
            have hmem_sdiff : f_k c∈Finset.univ \ S:=by
              dsimp only [f_k];rw [dif_pos h1]
              refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
              have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
              simp at this;omega
            have hcap1 : cap' (gNode v) (f_k c)=1:=by
              dsimp only [f_k];rw [dif_pos h1,hcap_gc,if_pos ⟨hp,hnf,h1,by simp;omega⟩]
            have hle : 1≤ ∑ y∈Finset.univ \ S,cap' (gNode v) y:=by
              rw [← hcap1];exact single_le_sum (fun _ _=>Nat.zero_le _) hmem_sdiff
            omega
          · rw [not_nonempty_iff_eq_empty.mp hne1];simp
        dsimp only [Cv0,Cv1] at hv_part hg_part;omega
      · rw [if_neg hgS,add_zero]
        have hg_not_img : gNode v∉Cv0.image f_k:=fun h=>by
          obtain ⟨c,hc,heq⟩:=mem_image.mp h
          have h1 : 1≤ sc v c:=by have:=(mem_filter.mp hc).2.2.2;omega
          dsimp only [f_k] at heq;rw [dif_pos h1] at heq
          have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
        have hsub_ins : insert (gNode v) (Cv0.image f_k)⊆Finset.univ \ S :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _,hgS⟩) hfk_sub0
        have hsum_ins : 1+Cv0.card≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=by
          calc 1+Cv0.card
              ≤ cap' (vNode v) (gNode v)+∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
                rw [hcap_vg v];omega
            _=∑ y∈insert (gNode v) (Cv0.image f_k),cap' (vNode v) y:=(sum_insert hg_not_img).symm
            _≤ ∑ y∈Finset.univ \ S,cap' (vNode v) y:=sum_le_sum_of_subset hsub_ins
        dsimp only [Cv0] at hsum_ins;omega
    have hT3 : ∑ c : Fin m,cumCap evenFree c (b c)≤ ∑ u∈S_c,∑ y∈Finset.univ \ S,cap' u y:=by
      rw [sum_biUnion (fun c1 _ c2 _ hne=>disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _=>?_
      rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
      have hfilt_eq : (Finset.univ.filter fun k : Fin 13=>cNode c k∈S) =
          (Finset.univ.filter fun k : Fin 13=>k.1 < b c):=by
        ext k;simp only [mem_filter,mem_univ,true_and];exact hb_iff c k
      rw [hfilt_eq,← sum_sinkCap_eq_cumCap evenFree c (b c) (hb_le13 c)]
      refine sum_le_sum fun k _=>?_
      calc sinkCap evenFree c k=cap' (cNode c k) sink:=(hcap_csink c k).symm
        _≤ ∑ y∈Finset.univ \ S,cap' (cNode c k) y :=
            single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hsinkS⟩)
    have hT_split : ∑ v∈Finset.univ \ X,need v+∑ v∈X,need v=T:=by
      dsimp only [T];rw [← sum_union disjoint_sdiff.symm,union_comm,union_sdiff_of_subset (subset_univ X)]
    have hcut_b:=hcut b hb_le13
    have hX_le : ∑ v∈X,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
        ∑ v : Fin 13,(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v∈X,need v ≤
        ∑ v∈X,(need v -
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) +
        ∑ v∈X,
          ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card):=by
      rw [← sum_add_distrib];exact sum_le_sum fun v _=>by omega
    omega
private lemma exists_static_staircase_pairgroup_of_int_frac {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (D : ℕ) (hD : 0 < D) (X : Fin 13→ Fin m→ ℕ)
    (hX_le : ∀ v c,X v c≤ D)
    (hX_forb : ∀ v c,c∈forb v→ X v c=0)
    (hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D)
    (hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c)
    (hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c≤ D*cumCap evenFree c b) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  refine exists_static_staircase_pairgroup_schedule need forb pairG sc evenFree fun b hb=>?_
  suffices hmul : D*∑ v : Fin 13,(need v -
      ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
       min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      D*∑ c : Fin m,cumCap evenFree c (b c) from Nat.le_of_mul_le_mul_left hmul hD
  rw [mul_sum,mul_sum]
  have hper_v : ∀ v : Fin 13,
      D*(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=fun v=>by
    let G0:=Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
    let G1:=Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
    have hdisj : Disjoint G0 G1:=disjoint_left.mpr fun c h0 h1=>(mem_filter.mp h0).2.1 (mem_filter.mp h1).2.1
    have hsplit : ∑ c : Fin m,X v c ≤
        (∑ c∈G0,X v c)+(∑ c∈G1,X v c)+∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=by
      rw [← sum_union hdisj,← sum_filter,
          ← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m=>min 13 (sc v c)≤ b c) (fun c=>X v c),
          add_comm]
      refine Nat.add_le_add_right ?_ _
      calc ∑ c∈Finset.univ.filter (fun c : Fin m=>¬ min 13 (sc v c)≤ b c),X v c
          = ∑ c∈G0∪G1,X v c:=by
            symm;refine sum_subset ?_ ?_
            · intro c hc
              rcases mem_union.mp hc with h0 | h1
              · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h0).2.2.2⟩
              · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h1).2.2.2⟩
            · intro c hc hng
              have hlt : b c < min 13 (sc v c):=Nat.lt_of_not_ge (mem_filter.mp hc).2
              by_contra hne
              have hcf : c∉forb v:=fun h=>hne (hX_forb v c h)
              by_cases hp : c∈pairG v
              · exact hng (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
              · exact hng (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
        _≤ ∑ c∈G0∪G1,X v c:=le_rfl
    have hG0_le : ∑ c∈G0,X v c≤ D*G0.card:=by
      calc ∑ c∈G0,X v c≤ ∑ _c∈G0,D:=sum_le_sum fun c _=>hX_le v c
        _=D*G0.card:=by rw [sum_const,smul_eq_mul,mul_comm]
    have hG1_le : ∑ c∈G1,X v c≤ D*min 1 G1.card:=by
      by_cases hne : G1.Nonempty
      · have hpos : 1≤ G1.card:=card_pos.mpr hne
        have hmin1 : min 1 G1.card=1:=min_eq_left hpos
        rw [hmin1,mul_one]
        have hsub : G1⊆pairG v:=fun c hc=>(mem_filter.mp hc).2.1
        exact (sum_le_sum_of_subset hsub).trans (hX_pair v)
      · rw [not_nonempty_iff_eq_empty.mp hne];simp
    have hdem:=hX_dem v
    rw [Nat.mul_sub_left_distrib,mul_add]
    dsimp only [G0,G1] at hG0_le hG1_le hsplit
    omega
  calc ∑ v : Fin 13,D*(need v -
        ((Finset.univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card))
      ≤ ∑ v : Fin 13,∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=sum_le_sum fun v _=>hper_v v
    _=∑ c : Fin m,∑ v : Fin 13,(if min 13 (sc v c)≤ b c then X v c else 0):=Finset.sum_comm
    _≤ ∑ c : Fin m,D*cumCap evenFree c (b c):=sum_le_sum fun c _=>by
        rw [← sum_filter];exact hX_cap c (b c) (hb c)
private def nonL2Rel (L : Finset B13) (v w : Fin 13) : Prop :=
  v≠w∧∀ e∈L,e.card=2→ ¬(v∈e∧w∈e)
private lemma nonL2Rel_iff_exists_L3 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    {v w : Fin 13} :
    nonL2Rel L v w↔ v≠w∧∃ b∈L.filter fun b=>3≤ b.card,v∈b∧w∈b:=by
  constructor
  · rintro ⟨hne,hno2⟩
    refine ⟨hne,?_⟩
    obtain ⟨b,hbL,hvb,hwb⟩:=hcov v w hne
    have hge2:=hsize b hbL
    have hne2 : b.card≠2:=fun h2=>hno2 b hbL h2 ⟨hvb,hwb⟩
    exact ⟨b,mem_filter.mpr ⟨hbL,by omega⟩,hvb,hwb⟩
  · rintro ⟨hne,b,hb3,hvb,hwb⟩
    refine ⟨hne,fun e heL he2 ⟨hve,hwe⟩=>?_⟩
    obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
    have hne_be : b≠e:=fun h=>by subst h;omega
    have hsub : ({v,w} : B13)⊆b∩e:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hvb,hve⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb,hwe⟩
    have hc:=card_le_card hsub
    rw [card_pair hne] at hc
    have:=hlin b hbL e heL hne_be
    omega
private lemma card_nonL2Rel_from (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (v : Fin 13) :
    (Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card =
      2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let Bv:=L3.filter fun b=>v∈b
  have hEq : (Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w)=Bv.biUnion (fun b=>b.erase v):=by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_erase,Bv,L3]
    rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
    constructor
    · rintro ⟨hne,b,hb3,hvb,hwb⟩
      exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb⟩
    · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb⟩
      exact ⟨hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
  rw [hEq,card_biUnion]
  · have hsum : ∑ b∈Bv,(b.erase v).card=∑ b∈Bv,(2+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
      have hle4:=hb4 b hbL
      rw [card_erase_of_mem hvb]
      split_ifs <;> omega
    rw [hsum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : (Bv.filter fun b=>b.card=4)=L4.filter fun b=>v∈b:=by
      ext b;simp only [Bv,L3,L4,mem_filter]
      constructor
      · rintro ⟨⟨⟨hbL,_⟩,hvb⟩,h4⟩;exact ⟨⟨hbL,h4⟩,hvb⟩
      · rintro ⟨⟨hbL,h4⟩,hvb⟩;exact ⟨⟨⟨hbL,by omega⟩,hvb⟩,h4⟩
    rw [hf];rfl
  · intro b1 h1 b2 h2 hne
    refine disjoint_left.mpr fun w hw1 hw2=>?_
    obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
    obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
    obtain ⟨hwne,hwb1⟩:=mem_erase.mp hw1
    obtain ⟨_,hwb2⟩:=mem_erase.mp hw2
    have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hv1,hv2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
    have hc:=card_le_card hsub
    rw [card_pair hwne.symm] at hc
    have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
    omega
private lemma sum_nonL2Rel_all (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) :
    ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card =
      6*(L.filter fun b=>3≤ b.card).card+6*(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  have h1 : ∑ v : Fin 13,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card =
      2*(∑ v : Fin 13,(L3.filter fun b=>v∈b).card) +
      ∑ v : Fin 13,(L4.filter fun b=>v∈b).card:=by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  rw [h1]
  have hsum_deg : ∀ S : Finset B13,∑ v : Fin 13,(S.filter fun b=>v∈b).card=∑ b∈S,b.card:=fun S=>by
    calc ∑ v : Fin 13,(S.filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈S,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈S,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈S,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
  rw [hsum_deg L3,hsum_deg L4]
  have hL3_sum : ∑ b∈L3,b.card=3*L3.card+L4.card:=by
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hL4_sum : ∑ b∈L4,b.card=4*L4.card:=by
    calc ∑ b∈L4,b.card=∑ _b∈L4,4:=sum_congr rfl fun b hb=>(mem_filter.mp hb).2
      _=4*L4.card:=by rw [sum_const,smul_eq_mul,mul_comm]
  rw [hL3_sum,hL4_sum];dsimp only [L3,L4];omega
private theorem bc_pen_ordered_pairs_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    ∑ v∈Vact,(Vact.filter fun w=>nonL2Rel L v w).card+(6*L3.card+6*L4.card) ≤
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card) +
        H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hsym : ∀ v w : Fin 13,nonL2Rel L v w↔ nonL2Rel L w v:=fun v w=>by
    constructor <;> rintro ⟨hne,h⟩ <;> exact ⟨hne.symm,fun e heL he2 ⟨h1,h2⟩=>h e heL he2 ⟨h2,h1⟩⟩
  let P_AA:=∑ v∈Vact,(Vact.filter fun w=>nonL2Rel L v w).card
  let P_AH:=∑ v∈Vact,(Hset.filter fun w=>nonL2Rel L v w).card
  let P_HA:=∑ v∈Hset,(Vact.filter fun w=>nonL2Rel L v w).card
  let P_HH:=∑ v∈Hset,(Hset.filter fun w=>nonL2Rel L v w).card
  have hpart_w : ∀ v : Fin 13,
      (Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card =
      (Vact.filter fun w=>nonL2Rel L v w).card+(Hset.filter fun w=>nonL2Rel L v w).card:=fun v=>by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [hu,filter_union,card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
  have htot : P_AA+P_AH+P_HA+P_HH=6*L3.card+6*L4.card:=by
    have h1:=sum_nonL2Rel_all L hsize hlin hcov hb4
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    have h1' : (∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card) +
        (∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card) =
        6*L3.card+6*L4.card:=by
      rw [← sum_union hdj,← hu];exact h1
    have hA : ∑ v∈Vact,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card=P_AA+P_AH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    have hH : ∑ v∈Hset,(Finset.univ.filter fun w : Fin 13=>nonL2Rel L v w).card=P_HA+P_HH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    omega
  have hAH_eq : P_AH=P_HA:=by
    calc P_AH=∑ v∈Vact,∑ w∈Hset,(if nonL2Rel L v w then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ w∈Hset,∑ v∈Vact,(if nonL2Rel L v w then 1 else 0):=Finset.sum_comm
      _=∑ w∈Hset,∑ v∈Vact,(if nonL2Rel L w v then 1 else 0) :=
            sum_congr rfl fun w _=>sum_congr rfl fun v _=>by simp [hsym v w]
      _=P_HA:=sum_congr rfl fun w _=>by rw [sum_boole];rfl
  have hsumA : P_AA+P_AH =
      ∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card):=by
    calc P_AA+P_AH=∑ v∈Vact,(Finset.univ.filter fun w=>nonL2Rel L v w).card:=by
            rw [← sum_add_distrib];exact sum_congr rfl fun v _=>(hpart_w v).symm
      _=∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card) :=
            sum_congr rfl fun v _=>card_nonL2Rel_from L hsize hlin hcov hb4 v
  have hHH_le : P_HH≤ H*(H - 1):=by
    calc P_HH=∑ v∈Hset,(Hset.filter fun w=>nonL2Rel L v w).card:=rfl
      _≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  have h2sum : 2*(P_AA+P_AH) =
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card):=by
    rw [hsumA,mul_sum];exact sum_congr rfl fun v _=>by omega
  change P_AA+(6*L3.card+6*L4.card)≤ _
  omega
private def sDot (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) : ℤ :=
  lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) 0
private lemma sparseDot_foldl_shift (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) (init : ℤ) :
    lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) init=init+sDot lam f:=by
  induction lam generalizing init with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [List.foldl_cons,sDot]
    rw [ih,ih (0+(p.2 : ℤ)*f p.1)]
    ring
private lemma sparseDot_sum {α : Type*} (S : Finset α) (lam : List (ℕ × ℕ)) (g : ℕ→ α→ ℤ) :
    ∑ x∈S,sDot lam (fun r=>g r x)=sDot lam (fun r=>∑ x∈S,g r x):=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hL : ∀ x∈S,rs.foldl (fun acc q=>acc+(q.2 : ℤ)*g q.1 x) ((p.2 : ℤ)*g p.1 x) =
        (p.2 : ℤ)*g p.1 x+sDot rs (fun r=>g r x):=fun x _ =>
      sparseDot_foldl_shift rs (fun r=>g r x) ((p.2 : ℤ)*g p.1 x)
    rw [sum_congr rfl hL,sum_add_distrib,← mul_sum,ih]
    rw [sparseDot_foldl_shift rs (fun r=>∑ x∈S,g r x) ((p.2 : ℤ)*∑ x∈S,g p.1 x)]
private lemma sparseDot_le (lam : List (ℕ × ℕ)) (f g : ℕ→ ℤ) (h : ∀ r,f r≤ g r) :
    sDot lam f≤ sDot lam g:=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift,sparseDot_foldl_shift]
    have hp : (p.2 : ℤ)*f p.1≤ (p.2 : ℤ)*g p.1 :=
      mul_le_mul_of_nonneg_left (h p.1) (Int.natCast_nonneg p.2)
    linarith
private theorem farkas_direct_bcpen_cap
    (Vact Ac : B13) (hAc_sub : Ac⊆Vact)
    (ty : Fin 13→ ℕ)
    (X : ℕ→ ℕ) (df : ℕ→ ℕ) (d3v d4v : ℕ→ ℕ)
    (D b L3c L4c H : ℕ)
    (hPAA : ∑ v∈Ac,df (ty v)+(6*L3c+6*L4c) ≤
      ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1))
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (S_lam mu : ℕ) (hS : 0 < S_lam) (lam : List (ℕ × ℕ))
    (hcol_in : ∀ v∈Ac,
      ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) +
        (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hcol_out : ∀ v∈Vact,v∉Ac →
      (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB+(mu : ℤ)*((H*(H - 1) : ℕ) : ℤ) ≤
      ((S_lam*D*b : ℕ) : ℤ)+(mu : ℤ)*((6*L3c+6*L4c : ℕ) : ℤ)) :
    ∑ v∈Ac,X (ty v)≤ D*b:=by
  suffices hmul : S_lam*∑ v∈Ac,X (ty v)≤ S_lam*(D*b) from
    Nat.le_of_mul_le_mul_left hmul hS
  have h1 : S_lam*∑ v∈Ac,X (ty v) ≤
      (∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)))+mu*∑ v∈Ac,df (ty v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v _=>by omega
  have h2 : ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) ≤
      sDot lam rowB:=by
    have hsplit : ∑ v∈Vact,((if v∈Ac then (S_lam*X (ty v) - mu*df (ty v) : ℕ) else 0 : ℤ) +
          (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ)) ≤
        ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=by
      refine sum_le_sum fun v hv=>?_
      by_cases hva : v∈Ac
      · simp only [if_pos hva];exact hcol_in v hva
      · simp only [if_neg hva,zero_add];exact hcol_out v hv hva
    have hA_eq : ∑ v∈Vact,(if v∈Ac then ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) else 0) =
        ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ):=by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hAc_sub,Nat.cast_sum]
    have hM_eq : ∑ v∈Vact,(mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) =
        (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ):=by
      rw [← mul_sum,← Nat.cast_sum]
    rw [sum_add_distrib,hA_eq,hM_eq] at hsplit
    calc _≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=hsplit
      _=sDot lam (fun r=>∑ v∈Vact,rowA r (ty v)):=sparseDot_sum Vact lam (fun r v=>rowA r (ty v))
      _≤ sDot lam rowB:=sparseDot_le lam _ _ hrows
  have hPAA_z : ((∑ v∈Ac,df (ty v) : ℕ) : ℤ)+((6*L3c+6*L4c : ℕ) : ℤ) ≤
      ((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ)+((H*(H - 1) : ℕ) : ℤ):=by
    exact_mod_cast hPAA
  have h1_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ) ≤
      ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Ac,df (ty v) : ℕ) : ℤ):=by
    exact_mod_cast h1
  have hmu_nn : (0 : ℤ)≤ (mu : ℤ):=Int.natCast_nonneg mu
  have hPAA_mul:=mul_le_mul_of_nonneg_left hPAA_z hmu_nn
  have hfin_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ)≤ ((S_lam*(D*b) : ℕ) : ℤ):=by
    have hcast : ((S_lam*D*b : ℕ) : ℤ)=((S_lam*(D*b) : ℕ) : ℤ):=by
      rw [Nat.mul_assoc]
    linarith
  exact_mod_cast hfin_z
private theorem hrow_L3_bound (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    4*L3.card+2*L4.card ≤
      2*∑ v∈Vact,(L3.filter fun b=>v∈b).card+H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=Finset.univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot_d3 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card +
      ∑ v∈Hset,(L3.filter fun b=>v∈b).card=3*L3.card+L4.card:=by
    have hu : (Finset.univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [← sum_union hdj,← hu]
    have hsum_deg : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [hsum_deg]
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hH_d3 : ∑ v∈Hset,(L3.filter fun b=>v∈b).card=∑ b∈L3,(b∩Hset).card:=by
    calc ∑ v∈Hset,(L3.filter fun b=>v∈b).card
        = ∑ v∈Hset,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L3,∑ v∈Hset,(if v∈b then 1 else 0):=Finset.sum_comm
      _=∑ b∈L3,(b∩Hset).card:=sum_congr rfl fun b _=>by
            rw [sum_boole]
            have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
            rw [hf];rfl
  have hquad : 2*∑ b∈L3,(b∩Hset).card ≤
      2*L3.card+∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
    have h2L3 : 2*L3.card=∑ _b∈L3,2:=by rw [sum_const,smul_eq_mul,mul_comm]
    rw [mul_sum,h2L3,← sum_add_distrib]
    refine sum_le_sum fun b _=>?_
    rcases (b∩Hset).card with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel];nlinarith
  have hP_HH : ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1)≤ H*(H - 1):=by
    have hper_v : ∀ v∈Hset,
        (Hset.filter fun w=>nonL2Rel L v w).card =
          ∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0):=fun v hvH=>by
      let Bv:=L3.filter fun b=>v∈b
      have hEq : (Hset.filter fun w=>nonL2Rel L v w)=Bv.biUnion (fun b=>(b∩Hset).erase v):=by
        ext w
        simp only [mem_filter,mem_biUnion,mem_erase,mem_inter,Bv,L3]
        rw [nonL2Rel_iff_exists_L3 L hsize hlin hcov]
        constructor
        · rintro ⟨hwH,hne,b,hb3,hvb,hwb⟩
          exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb,hwH⟩
        · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb,hwH⟩
          exact ⟨hwH,hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
      rw [hEq,card_biUnion]
      · rw [← sum_filter]
        refine sum_congr rfl fun b hb=>?_
        exact card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2,hvH⟩)
      · intro b1 h1 b2 h2 hne
        refine disjoint_left.mpr fun w hw1 hw2=>?_
        obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
        obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
        obtain ⟨hwne,hwb1'⟩:=mem_erase.mp hw1
        have hwb1 : w∈b1:=(mem_inter.mp hwb1').1
        obtain ⟨_,hwb2'⟩:=mem_erase.mp hw2
        have hwb2 : w∈b2:=(mem_inter.mp hwb2').1
        have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hv1,hv2⟩
          · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
        have hc:=card_le_card hsub
        rw [card_pair hwne.symm] at hc
        have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
        omega
    have hsum_eq : ∑ v∈Hset,(Hset.filter fun w=>nonL2Rel L v w).card =
        ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
      calc ∑ v∈Hset,(Hset.filter fun w=>nonL2Rel L v w).card
          = ∑ v∈Hset,∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0) :=
              sum_congr rfl fun v hv=>hper_v v hv
        _=∑ b∈L3,∑ v∈Hset,(if v∈b then (b∩Hset).card - 1 else 0):=Finset.sum_comm
        _=∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=sum_congr rfl fun b _=>by
              rw [← sum_filter,sum_const,smul_eq_mul]
              have hf : Hset.filter (fun v=>v∈b)=b∩Hset:=by ext v;simp [and_comm]
              rw [hf]
    rw [← hsum_eq]
    calc ∑ v∈Hset,(Hset.filter fun w=>nonL2Rel L v w).card
        ≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  omega
private theorem farkas_direct_infeas
    (Vact : B13) (ty : Fin 13→ ℕ)
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (lam : List (ℕ × ℕ))
    (hcol : ∀ v∈Vact,0≤ sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB < 0) :
    False:=by
  have h1 : (0 : ℤ)≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)) :=
    sum_nonneg fun v hv=>hcol v hv
  have h2 : ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v))≤ sDot lam rowB:=by
    rw [sparseDot_sum Vact lam (fun r v=>rowA r (ty v))]
    exact sparseDot_le lam _ _ hrows
  linarith
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  Finset.univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔ ∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
private def sumNat (n : ℕ) (f : ℕ→ ℕ) : ℕ :=
  (List.range n).foldl (fun acc j=>acc+f j) 0
private lemma sNEq (n : ℕ) (f : ℕ→ ℕ) :
    sumNat n f=∑ i : Fin n,f i.1:=by
  induction n with
  | zero=>simp [sumNat]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih]
    unfold sumNat
    rw [List.range_succ,List.foldl_append]
    simp
private def pairGPrevNat (allowB pairGB : ℕ→ Bool) (c : ℕ) : ℕ :=
  let bef:=sumNat c fun j=>if allowB j then 1 else 0
  let befPG:=sumNat c fun j=>if allowB j&&pairGB j then 1 else 0
  if pairGB c then bef - befPG else (bef - befPG)+min 1 befPG
private def pairGPrevBound {m : ℕ} (allow pairG : Finset (Fin m)) (c : Fin m) : ℕ :=
  let bef:=(allow.filter fun j=>j.1 < c.1).card
  let befPG:=(allow.filter fun j=>j.1 < c.1∧j∈pairG).card
  if c∈pairG then bef - befPG else (bef - befPG)+min 1 befPG
private lemma future_slack_pairgroup {m : ℕ} (Sch allow pairG : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hcard : Sch.card=nd) (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card≤ min (nd - 1) (pairGPrevBound allow pairG c):=by
  let Slt:=Sch.filter fun j=>j.1 < c.1
  let Sgt:=Sch.filter fun j=>c.1 < j.1
  have hpart_Sch : Slt.card+1+Sgt.card=Sch.card:=by
    have hdj1 : Disjoint Slt {c}:=disjoint_left.mpr fun j h1 h2=>by
      have:=(mem_filter.mp h1).2;rw [mem_singleton.mp h2] at this;omega
    have hdj2 : Disjoint (Slt∪{c}) Sgt:=disjoint_left.mpr fun j h1 h2=>by
      have hgt:=(mem_filter.mp h2).2
      rcases mem_union.mp h1 with hlt | heq
      · have:=(mem_filter.mp hlt).2;omega
      · rw [mem_singleton.mp heq] at hgt;omega
    have hu : (Slt∪{c})∪Sgt=Sch:=by
      ext j;simp only [Slt,Sgt,mem_union,mem_filter,mem_singleton]
      constructor
      · rintro ((⟨hj,_⟩ | rfl) | ⟨hj,_⟩);exact hj;exact hc;exact hj
      · intro hj
        rcases lt_trichotomy j.1 c.1 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hj,h1⟩)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr ⟨hj,h3⟩
    rw [← hu,card_union_of_disjoint hdj2,card_union_of_disjoint hdj1,card_singleton]
  have hSlt_eq : nd - 1 - Sgt.card=Slt.card:=by omega
  rw [hSlt_eq]
  refine le_min (by omega) ?_
  have hpart_lt : (Slt \ pairG).card+(Slt∩pairG).card=Slt.card:=by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hA_part : (allow.filter fun j=>j.1 < c.1∧j∉pairG).card +
      (allow.filter fun j=>j.1 < c.1∧j∈pairG).card =
      (allow.filter fun j=>j.1 < c.1).card:=by
    have hd : Disjoint (allow.filter fun j=>j.1 < c.1∧j∉pairG)
        (allow.filter fun j=>j.1 < c.1∧j∈pairG) :=
      disjoint_left.mpr fun j h1 h2=>(mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← card_union_of_disjoint hd];congr 1
    ext j;simp only [mem_union,mem_filter];tauto
  have h1 : (Slt \ pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∉pairG).card :=
    card_le_card fun j hj=>by
      have hjS:=(mem_sdiff.mp hj).1;have hjnp:=(mem_sdiff.mp hj).2
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hjS).1,(mem_filter.mp hjS).2,hjnp⟩
  dsimp only [pairGPrevBound]
  split_ifs with hcpg
  · have h2 : (Slt∩pairG).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro j hj
      have hjlt : j.1 < c.1:=(mem_filter.mp (mem_inter.mp hj).1).2
      have hne : j≠c:=fun h=>by rw [h] at hjlt;omega
      have hsub2 : ({j,c} : Finset (Fin m))⊆Sch∩pairG :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,hcpg⟩))
      have:=(card_pair hne).symm ▸ card_le_card hsub2;omega
    omega
  · have h2a : (Slt∩pairG).card≤ 1 :=
      (card_le_card fun j hj=>mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩).trans hpg
    have h2b : (Slt∩pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∈pairG).card :=
      card_le_card fun j hj=>mem_filter.mpr ⟨hsub (mem_filter.mp (mem_inter.mp hj).1).1,
        (mem_filter.mp (mem_inter.mp hj).1).2,(mem_inter.mp hj).2⟩
    omega
private def checkFlowTable (m nTF D : ℕ) (ndv : ℕ→ ℕ)
    (allowB pairGB : ℕ→ ℕ→ Bool) (avfT prevT scT XT : ℕ→ ℕ→ ℕ) : Bool :=
  Nat.blt 0 D &&
  (List.range nTF).all fun i =>
    Nat.ble (D*ndv i) (sumNat m (fun c=>XT i c)) &&
    Nat.ble (sumNat m (fun c=>if pairGB i c then XT i c else 0)) D &&
    (List.range m).all fun c =>
      Nat.ble (XT i c) D &&
      if allowB i c then
        Nat.blt 0 (scT i c) &&
        Nat.ble (scT i c+prevT i c) (avfT i c) &&
        Nat.beq (prevT i c) (min (ndv i - 1) (pairGPrevNat (allowB i) (pairGB i) c))
      else
        Nat.beq (XT i c) 0&&Nat.beq (scT i c) 0
set_option maxHeartbeats 800000 in
private theorem cDS (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    {m : ℕ} (hm : m≤ 11)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin (m+1))
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin (m+1))
    (cAct : Fin m→ Fin (m+1))
    (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i : Fin m,cAct i≠c_last)
    (ws : Fin m→ ℕ)
    (hws : ∀ i : Fin m,(cS c3 (cAct i)).card=ws i)
    (hSl_lt : (cS c3 c_last).card < 13 - m)
    (vstar : Option (Fin 13))
    (Vact : B13)
    (nTF D : ℕ) (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < nTF)
    (ndv : ℕ→ ℕ)
    (allowB pairGB : ℕ→ ℕ→ Bool)
    (avfT prevT scT XT : ℕ→ ℕ→ ℕ)
    (hFlow : checkFlowTable m nTF D ndv allowB pairGB avfT prevT scT XT=true)
    (hnd_Vact : ∀ v∈Vact,
      (L.filter fun e=>e.card=2∧v∈e).card - ndv (ty v) ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else 13 - m)
        else
          (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true→ v∉cS c3 (cAct c))
    (havf : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true →
      avfT (ty v) c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (hcap : ∀ c : Fin m,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>allowB (ty v) c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          prevT (ty v) c.1≤ b),
        XT (ty v) c.1≤ D*b) :
    False:=by
  let Slast : B13:=cS c3 c_last
  let d2 (v : Fin 13) : ℕ:=(L.filter fun e=>e.card=2∧v∈e).card
  let avail (v : Fin 13) (c : Fin m) : ℕ :=
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card
  unfold checkFlowTable at hFlow
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow
  obtain ⟨hDpos,hFlow_i⟩:=hFlow
  let need (v : Fin 13) : ℕ:=if v∈Vact then ndv (ty v) else 0
  let allow (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧allowB (ty v) c.1=true
  let forb (v : Fin 13) : Finset (Fin m):=Finset.univ \ allow v
  let pairG (v : Fin 13) : Finset (Fin m) :=
    Finset.univ.filter fun c : Fin m=>v∈Vact∧pairGB (ty v) c.1=true
  let sc (v : Fin 13) (c : Fin m) : ℕ :=
    if v∈Vact∧allowB (ty v) c.1=true then avail v c - prevT (ty v) c.1 else 0
  let X (v : Fin 13) (c : Fin m) : ℕ:=if v∈Vact then XT (ty v) c.1 else 0
  let evenFree (c : Fin m) : ℕ:=if (13 - ws c) % 2=0 then 13 - ws c - 1 else 0
  have hX_le : ∀ v c,X v c≤ D:=fun v c=>by
    dsimp only [X];split_ifs with hv
    · exact ((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1
    · omega
  have hX_forb : ∀ v c,c∈forb v→ X v c=0:=fun v c hc=>by
    dsimp only [X];split_ifs with hv
    · have hna : allowB (ty v) c.1=false:=by
        have hnot : c∉allow v:=(mem_sdiff.mp hc).2
        cases h : allowB (ty v) c.1
        · rfl
        · exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,hv,h⟩)
      have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
      rw [hna] at hc0
      simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
      exact hc0.1
    · rfl
  have hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.2
      rw [sNEq] at h1
      have hEq : ∑ c∈pairG v,X v c=∑ c : Fin m,if pairGB (ty v) c.1=true then XT (ty v) c.1 else 0:=by
        symm
        rw [← sum_filter]
        refine sum_congr ?_ fun c _=>by dsimp only [X];rw [if_pos hv]
        ext c;simp [pairG,hv]
      rw [hEq];exact h1
    · have hemp : pairG v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,sum_empty];omega
  have hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1
      rw [sNEq] at h1
      dsimp only [need,X]
      rw [if_pos hv]
      simpa [hv] using h1
    · dsimp only [need];rw [if_neg hv,mul_zero];exact Nat.zero_le _
  have hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈Finset.univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c ≤
        D*cumCap evenFree c b:=fun c b hb13=>by
    let Fset:=Finset.univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Fsub:=Vact.filter fun v : Fin 13=>allowB (ty v) c.1=true∧min 13 (avail v c - prevT (ty v) c.1)≤ b
    have hsum_eq : ∑ v∈Fset,X v c=∑ v∈Fsub,XT (ty v) c.1:=by
      have h1 : ∑ v∈Fset,X v c=∑ v∈Fset.filter (fun v=>v∈Vact∧allowB (ty v) c.1=true),X v c:=by
        symm;refine sum_subset (filter_subset _ _) fun v hvF hnot=>?_
        by_cases hv : v∈Vact
        · have hna : allowB (ty v) c.1=false:=by
            cases h : allowB (ty v) c.1;rfl;exact absurd (mem_filter.mpr ⟨hvF,hv,h⟩) hnot
          have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
          rw [hna] at hc0
          simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
          dsimp only [X];rw [if_pos hv];exact hc0.1
        · dsimp only [X];rw [if_neg hv]
      rw [h1]
      refine sum_congr ?_ fun v hv=>by
        dsimp only [X];rw [if_pos (mem_filter.mp hv).1]
      ext v
      simp only [Fset,Fsub,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hsc,hv,hal⟩
        refine ⟨hv,hal,?_⟩
        dsimp only [sc] at hsc;rw [if_pos ⟨hv,hal⟩] at hsc;exact hsc
      · rintro ⟨hv,hal,hsc⟩
        refine ⟨?_,hv,hal⟩
        dsimp only [sc];rw [if_pos ⟨hv,hal⟩];exact hsc
    rw [hsum_eq]
    by_cases hb0 : b=0
    · subst hb0
      have hemp : Fsub=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
        obtain ⟨hvA,hal,hle0⟩:=mem_filter.mp hv
        have hc0:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
        rw [hal] at hc0
        simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
        have hav:=havf v hvA c hal
        dsimp only [avail] at hle0
        omega
      rw [hemp,sum_empty];exact Nat.zero_le _
    · have hb_ge1 : 1≤ b:=Nat.pos_of_ne_zero hb0
      have hcard_Fsub : Fsub.card≤ 13 - ws c:=by
        have hsub : Fsub⊆Finset.univ \ cS c3 (cAct c):=fun v hv=>by
          obtain ⟨hvA,hal,_⟩:=mem_filter.mp hv
          exact mem_sdiff.mpr ⟨mem_univ _,hallow_disj v hvA c hal⟩
        calc Fsub.card≤ (Finset.univ \ cS c3 (cAct c)).card:=card_le_card hsub
          _=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have htriv : ∑ v∈Fsub,XT (ty v) c.1≤ D*(13 - ws c):=by
        calc ∑ v∈Fsub,XT (ty v) c.1
            ≤ ∑ _v∈Fsub,D:=sum_le_sum fun v hv =>
                ((hFlow_i (ty v) (hty_lt v (mem_filter.mp hv).1)).2 c.1 c.2).1
          _=D*Fsub.card:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ D*(13 - ws c):=Nat.mul_le_mul_left D hcard_Fsub
      by_cases hge : 13 - ws c≤ b
      · have hcc : 13 - ws c≤ cumCap evenFree c b:=by dsimp only [cumCap];omega
        exact htriv.trans (Nat.mul_le_mul_left D hcc)
      · have hlt : b < 13 - ws c:=by omega
        by_cases hev_skip : (13 - ws c) % 2=0∧b=13 - ws c - 1
        · have hcc : cumCap evenFree c b=13 - ws c:=by
            have h1:=hev_skip.1;have h2:=hev_skip.2
            dsimp only [cumCap,evenFree]
            split_ifs <;> omega
          rw [hcc];exact htriv
        · have hcc : b≤ cumCap evenFree c b:=by dsimp only [cumCap];split_ifs <;> omega
          have hFsub_eq : Fsub=Vact.filter (fun v=>allowB (ty v) c.1=true∧avail v c - prevT (ty v) c.1≤ b):=by
            ext v;simp only [Fsub,mem_filter]
            exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩,fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩⟩
          rw [hFsub_eq]
          exact (hcap c b hb_ge1 hlt hev_skip).trans (Nat.mul_le_mul_left D hcc)
  obtain ⟨Sch,hSch_card,hSch_disj,hSch_pg,hSch_cap⟩ :=
    exists_static_staircase_pairgroup_of_int_frac need forb pairG sc evenFree D hDpos X
      hX_le hX_forb hX_pair hX_dem hX_cap
  have hSch_allow : ∀ v,Sch v⊆allow v:=fun v c hc=>by
    have hnf : c∉forb v:=disjoint_left.mp (hSch_disj v) hc
    by_contra hna;exact hnf (mem_sdiff.mpr ⟨mem_univ _,hna⟩)
  let A (c : Fin m) : B13:=Finset.univ.filter fun v : Fin 13=>c∈Sch v
  have hsc_le_dyn : ∀ (c : Fin m) (v : Fin 13),c∈Sch v →
      0 < sc v c∧
      sc v c≤ avail v c - min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card):=fun c v hcSch=>by
    have hcal : c∈allow v:=hSch_allow v hcSch
    have hvA : v∈Vact:=(mem_filter.mp hcal).2.1
    have halc : allowB (ty v) c.1=true:=(mem_filter.mp hcal).2.2
    have hfc:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
    rw [halc] at hfc
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hfc
    obtain ⟨⟨hsc_pos,hsc_prev_le⟩,hprev_eq⟩:=hfc
    have hsc_val : sc v c=avail v c - prevT (ty v) c.1:=by dsimp only [sc];rw [if_pos ⟨hvA,halc⟩]
    have hav:=havf v hvA c halc
    refine ⟨by rw [hsc_val];dsimp only [avail];omega,?_⟩
    have hfut:=future_slack_pairgroup (Sch v) (allow v) (pairG v) (need v) c
      (hSch_allow v) (hSch_card v) (hSch_pg v) hcSch
    have hfut_eq : (Sch v).filter (fun j : Fin m=>c.1 < j.1) =
        Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t':=by
      ext j;simp only [A,mem_filter,mem_univ,true_and,and_comm]
    rw [hfut_eq] at hfut
    have hbef_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1).card =
        sumNat c.1 fun j=>if allowB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj;exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,(mem_filter.mp hj).2⟩,j.2⟩,Fin.ext rfl⟩
    have hbefPG_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1∧j∈pairG v).card =
        sumNat c.1 fun j=>if allowB (ty v) j&&pairGB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2.1⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2,(mem_filter.mp (mem_filter.mp hj).2.2).2.2⟩⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hba:=Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,hba.1⟩,j.2,mem_filter.mpr ⟨mem_univ _,hvA,hba.2⟩⟩,Fin.ext rfl⟩
    have hpg_iff : c∈pairG v↔ pairGB (ty v) c.1=true:=by simp [pairG,hvA]
    have hprev_match : prevT (ty v) c.1=min (need v - 1) (pairGPrevBound (allow v) (pairG v) c):=by
      rw [hprev_eq]
      dsimp only [need,pairGPrevNat,pairGPrevBound]
      rw [if_pos hvA,hbef_eq,hbefPG_eq]
      by_cases hpg : pairGB (ty v) c.1=true
      · rw [if_pos hpg,if_pos (hpg_iff.mpr hpg)]
      · rw [if_neg hpg,if_neg (fun h=>hpg (hpg_iff.mp h))]
    have hmin_le : min (Finset.univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card) ≤
        prevT (ty v) c.1:=by
      rw [hprev_match];exact (min_le_right _ _).trans hfut
    rw [hsc_val];dsimp only [avail] at hav ⊢;omega
  have hprec:=bPDFE L (cS c3) cAct hcAct_inj need A
    (fun c=>disjoint_left.mpr fun v hvA hvS=>by
      have hcal:=hSch_allow v (mem_filter.mp hvA).2
      exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS)
    (fun v=>by
      have : (Finset.univ.filter fun c : Fin m=>v∈A c)=Sch v:=by ext c;simp [A]
      rw [this,hSch_card v])
    (fun c=>by
      let U:=Finset.univ \ cS c3 (cAct c)
      have hU_card : U.card=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have hAU : A c⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
        have hcal:=hSch_allow v (mem_filter.mp hv).2
        exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS⟩
      by_cases hUev : U.card % 2=0
      · refine exists_staircase_enum_even (A c) U (fun v=>sc v c) hAU hUev (fun b hb=>by
          have h1:=hSch_cap c b
          have hblt : b < 13 - ws c - 1:=by rw [hU_card] at hb;omega
          have hev_c : (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hev_c,ite_true] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨hpos,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_pos hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            have hmin_pos : 0 < min (j.1+1) (U.card - 1):=by
              have hUpos : 2≤ U.card:=by have:=card_pos.mpr ⟨f j,hAU hfjA⟩;omega
              omega
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ hmin_pos hle_sub⟩
      · refine exists_staircase_enum (A c) (fun v=>sc v c) (fun b=>by
          have h1:=hSch_cap c b
          have hnev_c : ¬ (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hnev_c,ite_false] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j
            have ⟨_,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_neg hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ (Nat.succ_pos j.1) hle_sub⟩)
  obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
  have hN0_last : N0 c_last=∅:=hN0_empty c_last fun i=>hcAct_ne i
  have hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e:=fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx=>mcS.mpr ⟨A,rfl,hx⟩)
  have hrem_le : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v:=fun v=>by
    have hc:=hN0_cov v
    have hpart : ((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e=>e.card=2∧v∈e)∩Finset.univ.biUnion N0).card=d2 v:=by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
    omega
  have hrem_bound : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N0).card ≤
      if vstar=some v then
        (if v∈Slast then 12 - m else 13 - m)
      else
        (if v∈Slast then 11 - m else 12 - m):=fun v=>by
    have h1:=hrem_le v
    by_cases hvA : v∈Vact
    · have h2:=hnd_Vact v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_pos hvA] at h1
      exact h1.trans h2
    · have h2:=hnd_out v hvA
      dsimp only [need,d2,Slast] at h1 h2 ⊢
      rw [if_neg hvA,Nat.sub_zero] at h1
      exact h1.trans h2
  cases hvs : vstar with
  | none =>
    exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last (0 : Fin 13) N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by
        have h:=hrem_bound v;rw [hvs,if_neg (by simp)] at h
        split_ifs at h <;> omega)
      (fun A hAc v hv _=>by
        have h:=hrem_bound v
        have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
        rw [hvs,if_neg (by simp),if_pos hsl] at h;omega)
  | some s =>
    by_cases hsSl : s∈Slast
    · exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last s N0
        hN0_sub hN0_match hN0_disjB hN0_last
        (fun v=>by
          have h:=hrem_bound v;rw [hvs] at h
          by_cases hvs' : v=s
          · subst hvs';rw [if_pos rfl,if_pos hsSl] at h;omega
          · rw [if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
        (fun A hAc v hv hvs'=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
    · exact cKSS L hMcore (m+1) (by omega) c3 hc3 c_last s
        (fun A hAc hsA=>hsSl (mcS.mpr ⟨A,hAc,hsA⟩))
        (by
          have heq : (Finset.univ.filter fun v : Fin 13 =>
              ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1)=Slast:=by
            ext v;simp only [mem_filter,mem_univ,true_and,Slast,mcS]
          rw [heq];dsimp only [Slast];omega)
        N0 hN0_sub hN0_match hN0_disjB hN0_last
        (by
          have h:=hrem_bound s;rw [hvs,if_pos rfl,if_neg hsSl] at h;omega)
        (fun v hvs'=>by
          have h:=hrem_bound v;rw [hvs,if_neg (by simp [Ne.symm hvs'])] at h
          split_ifs at h <;> omega)
        (fun A hAc v hv=>by
          have h:=hrem_bound v
          have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          have hvs' : v≠s:=fun h=>hsSl (h ▸ hsl)
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
private def extRowA (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c : ℕ) (r i : ℕ) : ℤ :=
  if r < nR0 then baseA r i
  else if r=nR0 then 1
  else if r=nR0+1 then -1
  else if r=nR0+2 then -2*(d3v i : ℤ)
  else if r=nR0+3 then if inCB i c then 0 else 1
  else if r=nR0+4 then if inCB i c then 0 else -1
  else 0
private def extRowB (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (r : ℕ) : ℤ :=
  if r < nR0 then baseB r
  else if r=nR0 then ((13 - H : ℕ) : ℤ)
  else if r=nR0+1 then -((13 - H : ℕ) : ℤ)
  else if r=nR0+2 then ((H*(H - 1) : ℕ) : ℤ) - ((4*L3c+2*n4 : ℕ) : ℤ)
  else if r=nR0+3 then (uc : ℤ)
  else if r=nR0+4 then -(uc : ℤ)
  else 0
private structure K7TRow where
  (d3 d4 sl nd m6 b4 : ℕ)
  (isS : Bool)
  (al pg : ℕ)
  (av0 pr0 sc0 x0 av1 pr1 sc1 x1 av2 pr2 sc2 x2 av3 pr3 sc3 x3 av4 pr4 sc4 x4 av5 pr5 sc5 x5 : ℕ)
private def K7TRow.cAllow (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.al c
private def K7TRow.cPairG (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.pg c
private def K7TRow.inC (t : K7TRow) (c : ℕ) : Bool:=Nat.testBit t.m6 c
private def K7TRow.cAvf (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.av0 | 1=>t.av1 | 2=>t.av2 | 3=>t.av3 | 4=>t.av4 | _=>t.av5
private def K7TRow.cPrev (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.pr0 | 1=>t.pr1 | 2=>t.pr2 | 3=>t.pr3 | 4=>t.pr4 | _=>t.pr5
private def K7TRow.cSc (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.sc0 | 1=>t.sc1 | 2=>t.sc2 | 3=>t.sc3 | 4=>t.sc4 | _=>t.sc5
private def K7TRow.cX (t : K7TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.x0 | 1=>t.x1 | 2=>t.x2 | 3=>t.x3 | 4=>t.x4 | _=>t.x5
private inductive FastCap where
  | univ (s : ℕ) (lam : List (ℕ × ℕ))
  | byHuc (get : ℕ→ ℕ→ ℕ × ℕ × List (ℕ × ℕ))
private def extRowBNat (nR0 L3c n4 H uc : ℕ) (rowBN : ℕ→ ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowBN r
  else match r - nR0 with
    | 0=>(13 - H,0)
    | 1=>(0,13 - H)
    | 2=>(H*(H - 1),4*L3c+2*n4)
    | 3=>(uc,0)
    | 4=>(0,uc)
    | _=>(0,0)
private def dNL (f : ℕ→ ℕ × ℕ) : List (ℕ × ℕ)→ ℕ→ ℕ→ ℕ × ℕ
  | [],ap,an=>(ap,an)
  | (r,v) :: rest,ap,an =>
    match f r with
    | (p,n)=>dNL f rest (ap+v*p) (an+v*n)
private lemma sparseDot_foldl_shift__d2 (l : List (ℕ × ℕ)) (g : ℕ→ ℤ) (init : ℤ) :
    l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) init =
      init+l.foldl (fun acc p=>acc+(p.2 : ℤ)*g p.1) 0:=by
  induction l generalizing init with
  | nil=>simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih,ih (0+(hd.2 : ℤ)*g hd.1)]
    ring
private lemma dotNatLoop_spec (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) :
    ∀ (lam : List (ℕ × ℕ)) (ap an : ℕ),
      ((dNL f lam ap an).1 : ℤ) - ((dNL f lam ap an).2 : ℤ) =
        ((ap : ℤ) - (an : ℤ))+sDot lam g:=by
  intro lam
  induction lam with
  | nil=>intro ap an;simp [dNL,sDot]
  | cons hd tl ih =>
    intro ap an
    rcases hd with ⟨r,v⟩
    simp only [dNL,sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl g ((v : ℤ)*g r)]
    have h1:=ih (ap+v*(f r).1) (an+v*(f r).2)
    have h2:=hfg r
    rw [h1]
    unfold sDot
    push_cast
    rw [← h2];ring
private lemma dNLeq (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (hfg : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) (lam : List (ℕ × ℕ)) :
    ((dNL f lam 0 0).1 : ℤ) - ((dNL f lam 0 0).2 : ℤ)=sDot lam g:=by
  have h:=dotNatLoop_spec f g hfg lam 0 0
  linarith
private def cWt6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  ∑ B∈Finset.univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSz6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  (Finset.univ.filter (fun B : ↑L3=>f B=c)).card
private lemma cScW6 {L3 : Finset B13}
    (f : ↑L3→ Fin 6) (hf : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (c : Fin 6) :
    (cS f c).card=cWt6 f c:=by
  let cls:=Finset.univ.filter fun B : ↑L3=>f B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=by
    intro B₁ h1 B₂ h2 hne
    show Disjoint B₁.1 B₂.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hf B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS f c=cls.biUnion fun B=>B.1:=by
    ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj];rfl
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
private structure K6TRow where
  (d3 d4 sl nd m5 b4 : ℕ)
  (isS : Bool)
  (al pg fg : ℕ)
  (av0 pr0 sc0 x0 av1 pr1 sc1 x1 av2 pr2 sc2 x2 av3 pr3 sc3 x3 av4 pr4 sc4 x4 : ℕ)
private def K6TRow.cAllow (t : K6TRow) (c : ℕ) : Bool:=Nat.testBit t.al c
private def K6TRow.cPairG (t : K6TRow) (c : ℕ) : Bool:=Nat.testBit t.pg c
private def K6TRow.cForced (t : K6TRow) (c : ℕ) : Bool:=Nat.testBit t.fg c
private def K6TRow.inC (t : K6TRow) (c : ℕ) : Bool:=Nat.testBit t.m5 c
private def K6TRow.cAvf (t : K6TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.av0 | 1=>t.av1 | 2=>t.av2 | 3=>t.av3 | _=>t.av4
private def K6TRow.cPrev (t : K6TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.pr0 | 1=>t.pr1 | 2=>t.pr2 | 3=>t.pr3 | _=>t.pr4
private def K6TRow.cSc (t : K6TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.sc0 | 1=>t.sc1 | 2=>t.sc2 | 3=>t.sc3 | _=>t.sc4
private def K6TRow.cX (t : K6TRow) (c : ℕ) : ℕ :=
  match c with | 0=>t.x0 | 1=>t.x1 | 2=>t.x2 | 3=>t.x3 | _=>t.x4
private def eR6 (nR0 : ℕ) (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (c : ℕ) (r : ℕ) (t : K6TRow) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowAN r t
  else match r - nR0 with
    | 0=>(1,0)
    | 1=>(0,1)
    | 2=>(0,2*t.d3)
    | 3=>if t.inC c then (0,0) else (1,0)
    | 4=>if t.inC c then (0,0) else (0,1)
    | _=>(0,0)
private def checkInfeasFastK6 (rows : List K6TRow) (nR0 L3c n4 H uc c : ℕ)
    (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  match lam with
  | []=>false
  | h :: tl =>
    let lamF:=h :: tl
    match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lamF 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      rows.all fun t =>
        match dNL (fun r=>eR6 nR0 rowAN c r t) lamF 0 0 with
        | (ap,an)=>Nat.ble an ap
private def checkUnivCapFastK6 (rows : List K6TRow) (D c b : ℕ)
    (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (s_lam : ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s_lam &&
  match dNL rowBN lam 0 0 with
  | (bp,bn) =>
    Nat.ble bp (bn+s_lam*D*b) &&
    rows.all fun t =>
      match dNL (fun r=>rowAN r t) lam 0 0 with
      | (ap,an) =>
        let lhs:=if t.cAllow c&&Nat.ble (t.cSc c) b then s_lam*t.cX c else 0
        Nat.ble (lhs+an) ap
private def checkCapFastK6 (rows : List K6TRow) (nR0 L3c n4 D c b H uc : ℕ)
    (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (s_lam mu : ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s_lam &&
  match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0 with
  | (bp,bn) =>
    Nat.ble (bp+mu*(H*(H - 1))) (bn+s_lam*D*b+mu*(6*L3c+6*n4)) &&
    rows.all fun t =>
      match dNL (fun r=>eR6 nR0 rowAN c r t) lam 0 0 with
      | (ap,an) =>
        let pen:=if Nat.blt 0 mu then mu*(4*t.d3+2*t.d4) else 0
        let lhs :=
          if t.cAllow c&&Nat.ble (t.cSc c) b then
            let sX:=s_lam*t.cX c
            if Nat.blt 0 mu then sX - mu*(uc - 1 - b - t.cPrev c) else sX
          else 0
        Nat.ble (lhs+pen+an) ap
private def checkAllCapFastK6 (rows : List K6TRow) (nR0 L3c n4 D : ℕ) (wsN : ℕ→ ℕ)
    (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap) : Bool :=
  (List.range 14).all (fun H =>
    match hInfeas H with
    | []=>true
    | h :: tl =>
      let lam:=h :: tl
      lam.all (fun p=>Nat.blt p.1 (nR0+3)) &&
      checkInfeasFastK6 rows nR0 L3c n4 H 0 0 rowAN rowBN lam) &&
  (List.range 5).all (fun c =>
    (List.range 14).all fun H =>
      match hInfeas H with
      | _ :: _=>true
      | [] =>
        let ucMax:=min (13 - H) (13 - wsN c)
        (List.range (ucMax+1)).all fun uc =>
          match cHucInfeas c H uc with
          | []=>true
          | h :: tl=>checkInfeasFastK6 rows nR0 L3c n4 H uc c rowAN rowBN (h :: tl)) &&
  (List.range 5).all fun c =>
    let u:=13 - wsN c
    (List.range u).all fun b =>
      if Nat.blt 0 b&&!(Nat.beq (u % 2) 0&&Nat.beq b (u - 1)) then
        match capOf c b with
        | FastCap.univ s_lam lam=>checkUnivCapFastK6 rows D c b rowAN rowBN s_lam lam
        | FastCap.byHuc get =>
          (List.range 14).all fun H =>
            match hInfeas H with
            | _ :: _=>true
            | [] =>
              let ucMax:=min (13 - H) u
              (List.range (ucMax+1)).all fun uc =>
                if Nat.blt b uc then
                  match cHucInfeas c H uc with
                  | _ :: _=>true
                  | [] =>
                    match get H uc with
                    | (s_lam,mu,lam) =>
                      if Nat.beq s_lam 0 then checkInfeasFastK6 rows nR0 L3c n4 H uc c rowAN rowBN lam
                      else checkCapFastK6 rows nR0 L3c n4 D c b H uc rowAN rowBN s_lam mu lam
                else true
      else true
private lemma extRowANatK6_spec (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (rowAN : ℕ→ K6TRow→ ℕ × ℕ)
    (rows : List K6TRow) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c i : ℕ) (hi : i < rows.length)
    (hd3 : (rows.get ⟨i,hi⟩).d3=d3v i)
    (hin : (rows.get ⟨i,hi⟩).inC c=inCB i c)
    (hrowA : ∀ r < nR0,((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (r : ℕ) :
    ((eR6 nR0 rowAN c r (rows.get ⟨i,hi⟩)).1 : ℤ) -
      ((eR6 nR0 rowAN c r (rows.get ⟨i,hi⟩)).2 : ℤ) =
      extRowA nR0 baseA d3v inCB c r i:=by
  unfold eR6 extRowA
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowA r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp [hd3];omega
    · cases h : (rows.get ⟨i,hi⟩).inC c
      · have : inCB i c=false:=by rw [← hin,h]
        simp [this]
      · have : inCB i c=true:=by rw [← hin,h]
        simp [this]
    · cases h : (rows.get ⟨i,hi⟩).inC c
      · have : inCB i c=false:=by rw [← hin,h]
        simp [this]
      · have : inCB i c=true:=by rw [← hin,h]
        simp [this]
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      rcases Nat.exists_eq_add_of_le (show 5≤ r - nR0 by omega) with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega];simp
private lemma extRowBNatK6_spec (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowB : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r) (r : ℕ) :
    ((extRowBNat nR0 L3c n4 H uc rowBN r).1 : ℤ) - ((extRowBNat nR0 L3c n4 H uc rowBN r).2 : ℤ) =
      extRowB nR0 L3c n4 H uc baseB r:=by
  unfold extRowBNat extRowB
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowB r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp
    · simp
    · simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      rcases Nat.exists_eq_add_of_le (show 5≤ r - nR0 by omega) with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega];simp
private lemma sparseDot_congrK6 {lam : List (ℕ × ℕ)} {f g : ℕ→ ℤ}
    (h : ∀ p∈lam,f p.1=g p.1) : sDot lam f=sDot lam g:=by
  induction lam with
  | nil=>rfl
  | cons hd tl ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hshift : ∀ (l : List (ℕ × ℕ)) (fn : ℕ→ ℤ) (init : ℤ),
        l.foldl (fun acc p=>acc+(p.2 : ℤ)*fn p.1) init =
          init+l.foldl (fun acc p=>acc+(p.2 : ℤ)*fn p.1) 0:=by
      intro l fn;induction l with
      | nil=>intro init;simp
      | cons x xs ihs =>
        intro init;simp only [List.foldl_cons]
        rw [ihs,ihs (0+(x.2 : ℤ)*fn x.1)];ring
    rw [hshift tl f,hshift tl g,h hd List.mem_cons_self]
    congr 1;exact ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
set_option maxHeartbeats 800000 in
private theorem hCap6 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 6)
    (cAct : Fin 5→ Fin 6)
    (ws : Fin 5→ ℕ) (wsN : ℕ→ ℕ)
    (hws : ∀ c : Fin 5,(cS c3 (cAct c)).card=ws c)
    (hwsN : ∀ c : Fin 5,wsN c.1=ws c)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (Vact : B13) (rows : List K6TRow) (nR0 D : ℕ)
    (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < rows.length)
    (rowD : ℕ→ K6TRow) (hrowD : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hinCB : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (cAct c))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (cAct c))
    (hXT_le : ∀ i < rows.length,∀ c < 5,(rowD i).cX c≤ D)
    (hsc_le_avf : ∀ i < rows.length,∀ c < 5,(rowD i).cAllow c=true→ (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c)
    (havf : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (baseA : ℕ→ ℕ→ ℤ) (baseB : ℕ→ ℤ)
    (hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r)
    (rowAN : ℕ→ K6TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowA_all : ∀ i (hi : i < rows.length) (r : ℕ),
      ((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (hrowB_all : ∀ r : ℕ,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap)
    (hchk : checkAllCapFastK6 rows nR0 L3c n4 D wsN rowAN rowBN hInfeas cHucInfeas capOf=true) :
    ∀ c : Fin 5,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>(rowD (ty v)).cAllow c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          (rowD (ty v)).cPrev c.1≤ b),
        (rowD (ty v)).cX c.1≤ D*b:=by
  unfold checkAllCapFastK6 at hchk
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hchk
  obtain ⟨⟨hChkH,hChkCHuc⟩,hChkCap⟩:=hchk
  let d3v : ℕ→ ℕ:=fun i=>(rowD i).d3
  let d4v : ℕ→ ℕ:=fun i=>(rowD i).d4
  let inCB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).inC c
  let allowB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).cAllow c
  let prevT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cPrev c
  let scT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cSc c
  let XT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cX c
  have hInfeas_sound : ∀ (c : Fin 5) (H uc : ℕ) (lam : List (ℕ × ℕ)),
      (∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v)≤ extRowB nR0 L3c n4 H uc baseB r) →
      checkInfeasFastK6 rows nR0 L3c n4 H uc c.1 rowAN rowBN lam=true→ False:=by
    intro c H uc lam hext hci
    unfold checkInfeasFastK6 at hci
    cases lam with
    | nil=>simp at hci
    | cons hd tl =>
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci
      obtain ⟨hrhs,hcols⟩:=hci
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext (hd :: tl) ?_ ?_
      · intro v hv
        have hi : ty v < rows.length:=hty_lt v hv
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
        have hdot:=dNLeq (fun r=>eR6 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
          (fun r=>extRowANatK6_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' _=>hrowA_all (ty v) hi r') r) (hd :: tl)
        omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
          (extRowB nR0 L3c n4 H uc baseB) (extRowBNatK6_spec nR0 L3c n4 H uc baseB rowBN (fun r _=>hrowB_all r)) (hd :: tl)
        omega
  intro c b hb1 hblt hev_skip
  have hcb_ok:=hChkCap c.1 c.2 b (by rw [hwsN c];exact hblt)
  have hcond : Nat.blt 0 b=true∧(!(Nat.beq ((13 - wsN c.1) % 2) 0&&Nat.beq b (13 - wsN c.1 - 1)))=true:=by
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff,Nat.blt_eq,hwsN c]
    refine ⟨by omega,?_⟩
    by_cases h1 : (13 - ws c) % 2=0
    · right;cases hb_eq : Nat.beq b (13 - ws c - 1);rfl
      exact absurd ⟨h1,Nat.beq_eq.mp hb_eq⟩ hev_skip
    · left;cases h1b : Nat.beq ((13 - ws c) % 2) 0;rfl
      exact absurd (Nat.beq_eq.mp h1b) h1
  rw [if_pos hcond] at hcb_ok
  let Ac : B13:=Vact.filter fun v=>allowB (ty v) c.1=true∧
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card - prevT (ty v) c.1≤ b
  have hAc_sub : Ac⊆Vact:=filter_subset _ _
  have hinAc : ∀ v∈Ac,(allowB (ty v) c.1&&Nat.ble (scT (ty v) c.1) b)=true:=by
    intro v hv
    obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
    have hi:=hty_lt v hvV
    have hsc:=hsc_le_avf (ty v) hi c.1 c.2 hal
    have hav:=havf v hvV c hal
    simp only [Bool.and_eq_true,Nat.ble_eq,allowB,scT,prevT] at hsc hav hle ⊢
    exact ⟨hal,by omega⟩
  cases hcap_eq : capOf c.1 b with
  | univ s_lam lam =>
    rw [hcap_eq] at hcb_ok
    unfold checkUnivCapFastK6 at hcb_ok
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hcb_ok
    obtain ⟨hs_pos,hrhs,hcols⟩:=hcb_ok
    refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1) (fun _=>0) d3v d4v
      D b 0 0 0 (by simp) baseA baseB hbase s_lam 0 hs_pos lam ?_ ?_ ?_
    · intro v hvA
      have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hin:=hinAc v hvA
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
        rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
      have hXeq : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
      rw [if_pos hAeq,hXeq] at hcol
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((s_lam*XT (ty v) c.1 : ℕ) : ℤ)+((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by exact_mod_cast hcol
      simp only [zero_mul,Nat.sub_zero,Nat.cast_zero,add_zero]
      push_cast at hcolZ ⊢;linarith
    · intro v hvV _
      have hi:=hty_lt v hvV
      have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
      have hdot:=dNLeq (fun r=>rowAN r (rows.get ⟨ty v,hi⟩))
        (fun r=>baseA r (ty v)) (hrowA_all (ty v) hi) lam
      simp only [List.get_eq_getElem] at hcol hdot
      have hcolZ : ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 : ℤ) ≤
          ((dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1 : ℤ):=by
        have : (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).2 ≤
            (dNL (fun r=>rowAN r rows[ty v]) lam 0 0).1:=by omega
        exact_mod_cast this
      simp only [Nat.cast_zero,zero_mul,add_zero];linarith
    · have hdotB:=dNLeq rowBN baseB hrowB_all lam
      have hrhsZ : ((dNL rowBN lam 0 0).1 : ℤ)≤ ((dNL rowBN lam 0 0).2 : ℤ)+((s_lam*D*b : ℕ) : ℤ):=by
        exact_mod_cast hrhs
      push_cast at hrhsZ ⊢;linarith
  | byHuc get =>
    rw [hcap_eq] at hcb_ok
    let H : ℕ:=13 - Vact.card
    let uc : ℕ:=(Vact.filter fun v=>v∉cS c3 (cAct c)).card
    have hVact_le13 : Vact.card≤ 13:=(card_le_card (subset_univ Vact)).trans (by simp)
    have hH_lt14 : H < 14:=by omega
    have huc_le_Vact : uc≤ 13 - H:=by have : uc≤ Vact.card:=card_le_card (filter_subset _ _);omega
    have huc_le_ws : uc≤ 13 - ws c:=by
      have hsub : Vact.filter (fun v=>v∉cS c3 (cAct c))⊆Finset.univ \ cS c3 (cAct c) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hcard:=card_le_card hsub
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c] at hcard;exact hcard
    have hAc_sub_uc : Ac⊆Vact.filter (fun v=>v∉cS c3 (cAct c)):=fun v hv=>by
      obtain ⟨hvV,hal,_⟩:=mem_filter.mp hv;exact mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
    by_cases huc_le_b : uc≤ b
    · calc ∑ v∈Ac,XT (ty v) c.1
          ≤ ∑ _v∈Ac,D:=sum_le_sum fun v hv=>hXT_le (ty v) (hty_lt v (hAc_sub hv)) c.1 c.2
        _=D*Ac.card:=by rw [sum_const,smul_eq_mul,mul_comm]
        _≤ D*uc:=Nat.mul_le_mul_left D (card_le_card hAc_sub_uc)
        _≤ D*b:=Nat.mul_le_mul_left D huc_le_b
    have hb_lt_uc : b < uc:=by omega
    have hext_rows : ∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v) ≤
        extRowB nR0 L3c n4 H uc baseB r:=by
      intro r;unfold extRowA extRowB
      by_cases hr0 : r < nR0
      · simp only [hr0,↓reduceIte];exact hbase r
      simp only [hr0,↓reduceIte]
      by_cases h0 : r=nR0
      · simp only [h0,↓reduceIte,sum_const,nsmul_eq_mul,mul_one];omega
      simp only [h0,↓reduceIte]
      by_cases h1 : r=nR0+1
      · simp only [h1,↓reduceIte,sum_const,nsmul_eq_mul,mul_neg_one];omega
      simp only [h1,↓reduceIte]
      by_cases h2 : r=nR0+2
      · simp only [h2,↓reduceIte]
        have hrb:=hrow_L3_bound L hsize hlin hcov hb4 Vact
        have hVeq : ∑ v∈Vact,(-2*(d3v (ty v) : ℤ)) =
            -2*((∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card : ℕ) : ℤ):=by
          rw [← mul_sum,Nat.cast_sum]
          congr 1;exact sum_congr rfl fun v hv=>by rw [hd3 v hv]
        rw [hVeq];dsimp only at hrb;rw [hL3c,hn4] at hrb
        change 4*L3c+2*n4≤ 2*(∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card)+H*(H - 1) at hrb
        omega
      simp only [h2,↓reduceIte]
      have hnotc_card : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)=(uc : ℤ):=by
        have hfilt : Vact.filter (fun v=>¬ inCB (ty v) c.1=true)=Vact.filter (fun v=>v∉cS c3 (cAct c)):=by
          ext v;simp only [mem_filter]
          exact ⟨fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mpr hm)⟩,
                 fun ⟨hv,hn⟩=>⟨hv,fun hm=>hn ((hinCB v hv c).mp hm)⟩⟩
        rw [sum_ite,sum_const_zero,zero_add,hfilt,sum_const,nsmul_eq_mul,mul_one]
      by_cases h3 : r=nR0+3
      · simp only [h3,↓reduceIte,hnotc_card];exact le_rfl
      simp only [h3,↓reduceIte]
      by_cases h4 : r=nR0+4
      · simp only [h4,↓reduceIte]
        have hneg : ∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else -1) =
            -(∑ v∈Vact,(if inCB (ty v) c.1=true then (0 : ℤ) else 1)):=by
          rw [← sum_neg_distrib];exact sum_congr rfl fun v _=>by split_ifs <;> simp
        rw [hneg,hnotc_card]
      · simp [h4]
    cases hh_eq : hInfeas H with
    | cons hd tl =>
      have hh_ok:=hChkH H hH_lt14
      rw [hh_eq] at hh_ok
      simp only [Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hh_ok
      obtain ⟨hlt3,hci0⟩:=hh_ok
      exfalso;unfold checkInfeasFastK6 at hci0
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci0
      obtain ⟨hrhs,hcols⟩:=hci0
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext_rows (hd :: tl) ?_ ?_
      · intro v hv
        have hi:=hty_lt v hv
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
        have hdot:=dNLeq (fun r=>eR6 nR0 rowAN 0 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v))
          (fun r=>extRowANatK6_spec nR0 baseA rowAN rows d3v inCB 0 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' _=>hrowA_all (ty v) hi r') r) (hd :: tl)
        have hcg : sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v)) =
            sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v)) :=
          sparseDot_congrK6 fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowA
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H 0 rowBN)
          (extRowB nR0 L3c n4 H 0 baseB) (extRowBNatK6_spec nR0 L3c n4 H 0 baseB rowBN (fun r _=>hrowB_all r)) (hd :: tl)
        have hcg : sDot (hd :: tl) (extRowB nR0 L3c n4 H 0 baseB) =
            sDot (hd :: tl) (extRowB nR0 L3c n4 H uc baseB) :=
          sparseDot_congrK6 fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowB
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
    | nil =>
      have huc_lt : uc < min (13 - H) (13 - wsN c.1)+1:=by rw [hwsN c];omega
      cases hchu_eq : cHucInfeas c.1 H uc with
      | cons hd tl =>
        have hchu_ok:=hChkCHuc c.1 c.2 H hH_lt14
        rw [hh_eq] at hchu_ok
        simp only [List.all_eq_true,List.mem_range] at hchu_ok
        have hchu_uc:=hchu_ok uc huc_lt
        rw [hchu_eq] at hchu_uc
        exact absurd (hInfeas_sound c H uc (hd :: tl) hext_rows hchu_uc) id
      | nil =>
        simp only [List.all_eq_true,List.mem_range] at hcb_ok
        have hslice:=hcb_ok H hH_lt14
        rw [hh_eq] at hslice
        simp only [List.all_eq_true,List.mem_range] at hslice
        have hslice_uc:=hslice uc huc_lt
        rw [if_pos (by simp [Nat.blt_eq,hb_lt_uc]),hchu_eq] at hslice_uc
        rcases hget : get H uc with ⟨s_lam,mu,lam⟩
        rw [hget] at hslice_uc
        by_cases hs0 : s_lam=0
        · rw [if_pos (by simp [Nat.beq_eq,hs0])] at hslice_uc
          exact absurd (hInfeas_sound c H uc lam hext_rows hslice_uc) id
        · rw [if_neg (by simp [Nat.beq_eq,hs0])] at hslice_uc
          unfold checkCapFastK6 at hslice_uc
          simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true] at hslice_uc
          obtain ⟨hs_pos,hrhs,hcols⟩:=hslice_uc
          have hPAA : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1)+(6*L3c+6*n4) ≤
              ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1):=by
            have hbc:=bc_pen_ordered_pairs_bound L hsize hlin hcov hb4 Vact
            dsimp only at hbc;rw [hL3c,hn4] at hbc
            have hsum_d : ∑ v∈Vact,(4*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
                2*((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) =
                ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) :=
              sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
            have hdf_le : ∀ v∈Ac,uc - 1 - b - prevT (ty v) c.1 ≤
                (Vact.filter fun w=>nonL2Rel L v w).card:=by
              intro v hv
              obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
              let U:=Vact.filter fun w=>w∉cS c3 (cAct c)
              have hvU : v∈U:=mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
              have hUe : (U.erase v).card=uc - 1:=card_erase_of_mem hvU
              have hpart : ((U.erase v).filter fun w=>nonL2Rel L v w).card +
                  ((U.erase v).filter fun w=>¬ nonL2Rel L v w).card=uc - 1:=by
                rw [Finset.card_filter_add_card_filter_not,hUe]
              have hsub1 : (U.erase v).filter (fun w=>nonL2Rel L v w)⊆Vact.filter (fun w=>nonL2Rel L v w) :=
                fun w hw=>mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_filter.mp hw).1).2).1,(mem_filter.mp hw).2⟩
              have hsub2 : ((U.erase v).filter fun w=>¬ nonL2Rel L v w).card ≤
                  (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card:=by
                let f : Fin 13→ B13:=fun w=>{v,w}
                have hinj : Set.InjOn f (((U.erase v).filter fun w=>¬ nonL2Rel L v w : Finset (Fin 13)) : Set (Fin 13)):=by
                  intro w1 hw1 w2 hw2 heq
                  have hne1 : w1≠v:=(mem_erase.mp (mem_filter.mp hw1).1).1
                  have hm : w1∈({v,w2} : B13):=by
                    have h1 : w1∈f w1:=mem_insert_of_mem (mem_singleton_self w1)
                    rw [heq] at h1;exact h1
                  rcases mem_insert.mp hm with rfl | hm2
                  · exact absurd rfl hne1
                  · exact mem_singleton.mp hm2
                have himg : ((U.erase v).filter fun w=>¬ nonL2Rel L v w).image f ⊆
                    L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c)):=by
                  intro e he
                  obtain ⟨w,hw,rfl⟩:=mem_image.mp he
                  obtain ⟨hwUe,hnotR⟩:=mem_filter.mp hw
                  obtain ⟨hwne,hwU⟩:=mem_erase.mp hwUe
                  obtain ⟨_,hw_nc⟩:=mem_filter.mp hwU
                  have hv_nc:=hallow_disj v hvV c hal
                  unfold nonL2Rel at hnotR;push Not at hnotR
                  obtain ⟨e',he'L,he'2,hve',hwe'⟩:=hnotR hwne.symm
                  have heq_e : {v,w}=e':=eq_of_subset_of_card_le
                    (fun x hx=>by rcases mem_insert.mp hx with rfl | hx';exact hve';rw [mem_singleton.mp hx'];exact hwe')
                    (by rw [he'2,card_pair hwne.symm])
                  refine mem_filter.mpr ⟨show ({v,w} : B13)∈L from heq_e.symm ▸ he'L,card_pair hwne.symm,mem_insert_self v {w},
                    disjoint_left.mpr fun x hx hxc=>?_⟩
                  rcases mem_insert.mp hx with rfl | hx'
                  · exact hv_nc hxc
                  · rw [mem_singleton.mp hx'] at hxc;exact hw_nc hxc
                calc ((U.erase v).filter fun w=>¬ nonL2Rel L v w).card
                    = (((U.erase v).filter fun w=>¬ nonL2Rel L v w).image f).card:=(card_image_of_injOn hinj).symm
                  _≤ _:=card_le_card himg
              have h1:=card_le_card hsub1;omega
            have hsum_le : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1) ≤
                ∑ v∈Vact,(Vact.filter fun w=>nonL2Rel L v w).card :=
              (sum_le_sum hdf_le).trans (sum_le_sum_of_subset hAc_sub)
            rw [hsum_d] at hbc
            change _+(6*L3c+6*n4)≤ _+H*(H - 1) at hbc;omega
          refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1)
            (fun i=>uc - 1 - b - prevT i c.1) d3v d4v D b L3c n4 H hPAA
            (extRowA nR0 baseA d3v inCB c.1) (extRowB nR0 L3c n4 H uc baseB) hext_rows
            s_lam mu hs_pos lam ?_ ?_ ?_
          · intro v hvA
            have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hin:=hinAc v hvA
            have hdot:=dNLeq (fun r=>eR6 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANatK6_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' _=>hrowA_all (ty v) hi r') r) lam
            have hAeq : (rows.get ⟨ty v,hi⟩).cAllow c.1=true∧(rows.get ⟨ty v,hi⟩).cSc c.1≤ b:=by
              rw [← hrowD (ty v) hi];simpa [Bool.and_eq_true,Nat.ble_eq] using hin
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            have hXe : (rows.get ⟨ty v,hi⟩).cX c.1=XT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            have hpe : (rows.get ⟨ty v,hi⟩).cPrev c.1=prevT (ty v) c.1:=by rw [← hrowD (ty v) hi]
            rw [if_pos hAeq,hd3e,hd4e,hXe,hpe] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : (s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1)) +
                mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by
              by_cases hmu0 : mu=0
              · subst hmu0;simp at hcol ⊢;omega
              · have hmup : 0 < mu:=by omega
                rw [if_pos hmup,if_pos hmup] at hcol;exact hcol
            have hcolZ : (((s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1) : ℕ) : ℤ) +
                ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ)) ≤
                ((dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · intro v hvV _
            have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hdot:=dNLeq (fun r=>eR6 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANatK6_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' _=>hrowA_all (ty v) hi r') r) lam
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            rw [hd3e,hd4e] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by
              by_cases hmu0 : mu=0
              · subst hmu0;simp at hcol ⊢;omega
              · have hmup : 0 < mu:=by omega
                rw [if_pos hmup] at hcol;split_ifs at hcol <;> omega
            have hcolZ : ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ) ≤
                ((dNL (fun r=>eR6 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
              (extRowB nR0 L3c n4 H uc baseB) (extRowBNatK6_spec nR0 L3c n4 H uc baseB rowBN (fun r _=>hrowB_all r)) lam
            have hrhsZ : ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).1 : ℤ) +
                ((mu*(H*(H - 1)) : ℕ) : ℤ) ≤
                ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).2 : ℤ) +
                ((s_lam*D*b : ℕ) : ℤ)+((mu*(6*L3c+6*n4) : ℕ) : ℤ):=by
              exact_mod_cast hrhs
            push_cast at hrhsZ ⊢;linarith
private lemma mL3i {L L3 : Finset B13} (h : L3=L.filter fun b=>3≤ b.card) {b : B13} :
    b∈L3↔ b∈L∧3≤ b.card:=by rw [h,mem_filter]
private lemma degI13 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (v : Fin 13) :
    (L.filter fun e=>e.card=2∧v∈e).card +
    2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
    ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
  let Lv:=L.filter fun b=>v∈b
  have hpart : Finset.univ.erase v=Lv.biUnion fun b=>b.erase v:=by
    ext u
    simp only [mem_erase,mem_univ,and_true,mem_biUnion,Lv,mem_filter]
    constructor
    · intro huv
      obtain ⟨e,heL,hve,hue⟩:=hcov v u huv.symm
      exact ⟨e,⟨heL,hve⟩,huv,hue⟩
    · rintro ⟨e,_,huv,_⟩;exact huv
  have hdisj : (Lv : Set B13).PairwiseDisjoint (fun b=>b.erase v):=by
    intro a ha b hb hab
    show Disjoint _ _;rw [Finset.disjoint_left]
    intro u hua hub
    have huv : u≠v:=(mem_erase.mp hua).1
    have hsub : ({v,u} : B13)⊆a∩b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2,(mem_erase.mp hub).2⟩))
    have hc:=card_le_card hsub;rw [card_pair huv.symm] at hc
    have:=hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsum12 : ∑ b∈Lv,(b.card - 1)=12:=by
    have h1:=congrArg Finset.card hpart
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,card_biUnion hdisj] at h1
    rw [show (12 : ℕ)=13 - 1 by rfl,h1]
    exact sum_congr rfl fun b hb=>(card_erase_of_mem (mem_filter.mp hb).2).symm
  have hsplit : ∑ b∈Lv,(b.card - 1) =
      (Lv.filter fun b=>b.card=2).card +
      2*(Lv.filter fun b=>3≤ b.card).card +
      (Lv.filter fun b=>b.card=4).card:=by
    have hpt : ∀ b∈Lv,b.card - 1 =
        (if b.card=2 then 1 else 0) +
        (if 3≤ b.card then 2 else 0) +
        (if b.card=4 then 1 else 0):=fun b hb=>by
      have h2:=hsize b (mem_filter.mp hb).1
      have h4:=hb4 b (mem_filter.mp hb).1
      split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib]
    have h1 : ∑ b∈Lv,(if b.card=2 then 1 else 0)=(Lv.filter fun b=>b.card=2).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have h2 : ∑ b∈Lv,(if 3≤ b.card then 2 else 0)=2*(Lv.filter fun b=>3≤ b.card).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    have h3 : ∑ b∈Lv,(if b.card=4 then 1 else 0)=(Lv.filter fun b=>b.card=4).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [h1,h2,h3]
  have heq2 : Lv.filter (fun b=>b.card=2)=L.filter fun e=>e.card=2∧v∈e:=by
    ext b;simp [Lv];tauto
  have heq3 : Lv.filter (fun b=>3≤ b.card)=(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  have heq4 : Lv.filter (fun b=>b.card=4)=(L.filter fun b=>b.card=4).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  rw [← heq2,← heq3,← heq4];omega
private def k6Pr (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5)
  | 5=>(1,2) | 6=>(1,3) | 7=>(1,4) | 8=>(1,5)
  | 9=>(2,3) | 10=>(2,4) | 11=>(2,5)
  | 12=>(3,4) | 13=>(3,5) | _=>(4,5)
private def k6I6 (t : K6TRow) (c : ℕ) : Bool :=
  if Nat.blt c 5 then t.inC c else Nat.beq t.sl 1
private def k6R2 (cb2 : ℕ) : ℕ:=if Nat.beq cb2 99 then 5 else cb2
private def k6N4 (cb1 cb2 c : ℕ) : ℕ :=
  (if Nat.beq c cb1 then 1 else 0)+(if Nat.beq c (k6R2 cb2) then 1 else 0)
private def k6CH (szs6 ws6 n4s6 : ℕ→ ℕ) (a b s : ℕ) : Bool :=
  if Nat.beq a b then false
  else if Nat.ble 2 (szs6 a) then Nat.blt (ws6 a) (ws6 b+s)
  else
    ((List.range 6).any fun d =>
      !Nat.beq d a&&!Nat.beq d b&&Nat.ble 2 (szs6 d) &&
      ((Nat.blt (n4s6 d) (szs6 d)&&Nat.blt (3*(ws6 d - 3)) (s*ws6 b)) ||
       (Nat.blt 0 (n4s6 d)&&Nat.blt (4*(ws6 d - 4)) (s*ws6 b)))) ||
    (Nat.beq s 4&&Nat.ble 2 (szs6 b)&&Nat.blt (n4s6 b) (szs6 b)&&Nat.blt 3 (ws6 b))
private def k6AH (szs6 ws6 n4s6 : ℕ→ ℕ) (a b : ℕ) : Bool :=
  (!Nat.blt (n4s6 a) (szs6 a)||k6CH szs6 ws6 n4s6 a b 3) &&
  (!Nat.blt 0 (n4s6 a)||k6CH szs6 ws6 n4s6 a b 4)
private def k6PH (szs6 ws6 n4s6 : ℕ→ ℕ) (c1 c2 : ℕ) : ℕ :=
  let lb0:=ws6 c1+ws6 c2 - 13
  let lb1:=if k6AH szs6 ws6 n4s6 c1 c2 then max lb0 (szs6 c1) else lb0
  if k6AH szs6 ws6 n4s6 c2 c1 then max lb1 (szs6 c2) else lb1
private def k6MOD (szs6 ws6 : ℕ→ ℕ) : ℕ :=
  sumNat 6 fun c =>
    let n4c:=ws6 c - 3*szs6 c
    (szs6 c - n4c)*(1+n4c)
private def k6HS (szs6 ws6 n4s6 : ℕ→ ℕ) (c : ℕ) : ℕ :=
  sumNat 6 fun cp=>if Nat.beq cp c then 0 else k6PH szs6 ws6 n4s6 c cp
private def k6AN (cb1 cb2 : ℕ) (szs6 ws6 : ℕ→ ℕ) (useU01 hasStar useO10 : Bool) (o10c : ℕ)
    (r : ℕ) (t : K6TRow) : ℕ × ℕ :=
  let n4s6:=k6N4 cb1 cb2
  let cb2r:=k6R2 cb2
  let splitB4Real:=Nat.beq cb2 99||!Nat.beq cb1 cb2
  if Nat.blt r 9 then
    match r with
    | 0=>(1,0)
    | 1=>(t.d3,0)
    | 2=>(t.d4,0)
    | 3=>(5,t.d3)
    | 4=>(1,t.d4)
    | 5=>if Nat.beq t.d4 0 then (1,0) else (0,0)
    | 6=>if Nat.beq t.d4 0 then (5,t.d3) else (0,0)
    | 7=>(2*t.d3+t.d4,5)
    | _=>(2*t.d3+t.d4,5+t.sl)
  else if Nat.blt r 15 then
    if k6I6 t (r - 9) then (5,t.d3) else (0,0)
  else if Nat.beq r 15 then
    if useU01&&Nat.beq t.sl 1&&(!t.inC 0)&&(!t.inC 1) then (1,0) else (0,0)
  else if Nat.blt r 28 then
    let c:=(r - 16) / 2
    let sub:=(r - 16) % 2
    let ic:=k6I6 t c
    if Nat.beq sub 0 then (if ic then (1,0) else (0,0))
    else (if ic then (0,0) else (1,0))
  else if Nat.blt r 88 then
    let p:=(r - 28) / 4
    let sub:=(r - 28) % 4
    let (c1,c2):=k6Pr p
    let i1:=k6I6 t c1
    let i2:=k6I6 t c2
    let hlb:=k6PH szs6 ws6 n4s6 c1 c2
    match sub with
    | 0=>if i1&&i2 then (1,0) else (0,0)
    | 1=>if (!i1)&&(!i2) then (1,0) else (0,0)
    | 2=>if Nat.blt 0 hlb&&i1&&(!i2) then (1,0) else (0,0)
    | _=>if Nat.blt 0 hlb&&(!i1)&&i2 then (1,0) else (0,0)
  else if Nat.blt r 140 then
    if !splitB4Real then (0,0)
    else
      let b1:=Nat.beq t.b4 1
      let b2:=Nat.beq t.b4 2
      if Nat.blt r 92 then
        match r - 88 with
        | 0=>if b1 then (1,0) else (0,0)
        | 1=>if b2 then (1,0) else (0,0)
        | 2=>if !b1 then (1,0) else (0,0)
        | _=>if !b2 then (1,0) else (0,0)
      else
        let c:=(r - 92) / 8
        let sub:=(r - 92) % 8
        let ic:=k6I6 t c
        if Nat.beq c cb1 then
          match sub with
          | 0=>if ic&&(!b1) then (1,0) else (0,0)
          | 1=>if ic&&b2 then (1,0) else (0,0)
          | 3=>if (!b2)&&(!ic) then (1,0) else (0,0)
          | _=>(0,0)
        else if Nat.beq c cb2r then
          match sub with
          | 0=>if ic&&b1 then (1,0) else (0,0)
          | 1=>if ic&&(!b2) then (1,0) else (0,0)
          | 2=>if (!b1)&&(!ic) then (1,0) else (0,0)
          | _=>(0,0)
        else
          match sub with
          | 0=>if ic&&b1 then (1,0) else (0,0)
          | 1=>if ic&&b2 then (1,0) else (0,0)
          | 2=>if (!b1)&&(!ic) then (1,0) else (0,0)
          | 3=>if (!b2)&&(!ic) then (1,0) else (0,0)
          | 4=>if k6CH szs6 ws6 n4s6 cb1 c 4&&ic&&(!b1) then (1,0) else (0,0)
          | 5=>if k6CH szs6 ws6 n4s6 cb1 c 4&&b1&&(!ic) then (1,0) else (0,0)
          | 6=>if k6CH szs6 ws6 n4s6 cb2r c 4&&ic&&(!b2) then (1,0) else (0,0)
          | _=>if k6CH szs6 ws6 n4s6 cb2r c 4&&b2&&(!ic) then (1,0) else (0,0)
  else if Nat.beq r 140 then
    if hasStar&&t.isS then (1,0) else (0,0)
  else if Nat.beq r 141 then
    if hasStar&&t.isS then (0,1) else (0,0)
  else if Nat.beq r 142 then
    if useO10&&(!t.isS)&&Nat.beq t.d3 1&&Nat.beq t.d4 0&&Nat.beq t.sl 0&&t.inC o10c then (0,1) else (0,0)
  else (0,0)
private def k6BN (L3c wl cb1 cb2 I : ℕ) (szs6 ws6 : ℕ→ ℕ) (useU01 hasStar useO10 : Bool)
    (r : ℕ) : ℕ × ℕ :=
  let n4s6:=k6N4 cb1 cb2
  let cb2r:=k6R2 cb2
  let wl4:=Nat.beq cb2 99
  let splitB4Real:=wl4||!Nat.beq cb1 cb2
  if Nat.blt r 9 then
    match r with
    | 0=>(13,I)
    | 1=>(3*L3c+2,2*I)
    | 2=>(8,2*I)
    | 3=>(63,3*L3c)
    | 4=>(6,0)
    | 5=>(5+I,0)
    | 6=>(5*(5+I),k6MOD szs6 ws6)
    | 7=>(6*L3c,53+I)
    | _=>(6*L3c,53+wl+(if wl4 then 0 else I))
  else if Nat.blt r 15 then
    let c:=r - 9
    (4*ws6 c,k6HS szs6 ws6 n4s6 c)
  else if Nat.beq r 15 then
    (if useU01 then 1 else 0,0)
  else if Nat.blt r 28 then
    let c:=(r - 16) / 2
    let sub:=(r - 16) % 2
    if Nat.beq sub 0 then
      (ws6 c,if splitB4Real&&(Nat.beq c cb1||Nat.beq c cb2r) then I else 0)
    else (13,ws6 c)
  else if Nat.blt r 88 then
    let p:=(r - 28) / 4
    let sub:=(r - 28) % 4
    let (c1,c2):=k6Pr p
    let hlb:=k6PH szs6 ws6 n4s6 c1 c2
    match sub with
    | 0=>(szs6 c1*szs6 c2,if splitB4Real&&Nat.beq c1 cb1&&Nat.beq c2 cb2r then I else 0)
    | 1=>(13+szs6 c1*szs6 c2,ws6 c1+ws6 c2)
    | 2=>if Nat.blt 0 hlb then (ws6 c1,hlb) else (0,0)
    | _=>if Nat.blt 0 hlb then (ws6 c2,hlb) else (0,0)
  else if Nat.blt r 140 then
    if !splitB4Real then (0,0)
    else if Nat.blt r 92 then
      match r - 88 with
      | 0=>(4,I)
      | 1=>(4,I)
      | 2=>(9,0)
      | _=>(9,0)
    else
      let c:=(r - 92) / 8
      let sub:=(r - 92) % 8
      if Nat.beq c cb1 then
        match sub with
        | 0=>(ws6 c,4)
        | 1=>(szs6 c,I)
        | 3=>(9+szs6 c,ws6 c)
        | _=>(0,0)
      else if Nat.beq c cb2r then
        match sub with
        | 0=>(szs6 c,I)
        | 1=>(ws6 c,4)
        | 2=>(9+szs6 c,ws6 c)
        | _=>(0,0)
      else
        match sub with
        | 0=>(szs6 c,0)
        | 1=>(szs6 c,0)
        | 2=>(9+szs6 c,ws6 c)
        | 3=>(9+szs6 c,ws6 c)
        | 4=>if k6CH szs6 ws6 n4s6 cb1 c 4 then (ws6 c,1) else (0,0)
        | 5=>if k6CH szs6 ws6 n4s6 cb1 c 4 then (3,0) else (0,0)
        | 6=>if k6CH szs6 ws6 n4s6 cb2r c 4 then (ws6 c,1) else (0,0)
        | _=>if k6CH szs6 ws6 n4s6 cb2r c 4 then (3,0) else (0,0)
  else if Nat.beq r 140 then
    (if hasStar then 1 else 0,0)
  else if Nat.beq r 141 then
    (0,if hasStar then 1 else 0)
  else if Nat.beq r 142 then
    (0,if useO10 then 1 else 0)
  else (0,0)
private def k6BA (cb1 cb2 : ℕ) (szs6 ws6 : ℕ→ ℕ) (useU01 hasStar useO10 : Bool) (o10c : ℕ)
    (rowD : ℕ→ K6TRow) (r i : ℕ) : ℤ :=
  ((k6AN cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c r (rowD i)).1 : ℤ) -
  ((k6AN cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c r (rowD i)).2 : ℤ)
private def k6BB (L3c wl cb1 cb2 I : ℕ) (szs6 ws6 : ℕ→ ℕ) (useU01 hasStar useO10 : Bool) (r : ℕ) : ℤ :=
  ((k6BN L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10 r).1 : ℤ) -
  ((k6BN L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10 r).2 : ℤ)
private lemma k6CanHit_sound {L : Finset B13} {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (cb1 cb2 : ℕ) (hcb1_lt : cb1 < 6) (hcb2r_lt : k6R2 cb2 < 6)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,hcb1_lt⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,hcb2r_lt⟩)
    (szs6 ws6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hsurj : ∀ c : Fin 6,1≤ cSz6 c3 c)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 c3 a→ ∀ A : ↑L3,c3 A=a →
      cWt6 c3 a < cWt6 c3 b+A.1.card→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 d →
      ∀ A : ↑L3,c3 A=a→ ∀ C : ↑L3,c3 C=d →
      C.1.card*(cWt6 c3 d - C.1.card) < A.1.card*cWt6 c3 b →
      ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6),a≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 b →
      ∀ A : ↑L3,c3 A=a→ A.1.card=4→ ∀ C : ↑L3,c3 C=b→ C.1.card=3 →
      3 < cWt6 c3 b→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (a b : Fin 6) (s : ℕ) (A : ↑L3) (hAa : c3 A=c6 a) (hAs : A.1.card=s)
    (hch : k6CH szs6 ws6 (k6N4 cb1 cb2) a.1 b.1 s=true) :
    ∃ B : ↑L3,c3 B=c6 b∧(A.1∩B.1).Nonempty:=by
  have hmem_n4 : ∀ i : Fin 6,
      ((Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4)).card=k6N4 cb1 cb2 i.1:=by
    intro i
    obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
    have h4set : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4) =
        (if i.1=cb1 then ({⟨b₁,h1⟩} : Finset (↑L3)) else ∅) ∪
        (if i.1=k6R2 cb2 then ({⟨b₂,h2⟩} : Finset (↑L3)) else ∅):=by
      ext B;simp only [mem_filter,mem_univ,true_and,mem_union]
      constructor
      · rintro ⟨hBc,hB4⟩
        have hBL : B.1∈L:=((mL3i hL3_def).mp B.2).1
        by_cases hB1 : B.1=b₁
        · left;have hBe : B=⟨b₁,h1⟩:=Subtype.ext hB1;subst hBe
          have hi1 : i=⟨cb1,hcb1_lt⟩:=hc6_inj (hBc.symm.trans hc1)
          rw [if_pos (congrArg Fin.val hi1)];exact mem_singleton_self _
        · by_cases hB2 : B.1=b₂
          · right;have hBe : B=⟨b₂,h2⟩:=Subtype.ext hB2;subst hBe
            have hi2 : i=⟨k6R2 cb2,hcb2r_lt⟩:=hc6_inj (hBc.symm.trans hc2)
            rw [if_pos (congrArg Fin.val hi2)];exact mem_singleton_self _
          · have:=hrest3 B.1 hBL hB1 hB2;omega
      · intro h
        rcases h with h | h
        · split_ifs at h with hi1
          · rw [mem_singleton.mp h];exact ⟨hc1.trans (congrArg c6 (Fin.ext hi1.symm)),hb₁4⟩
          · simp at h
        · split_ifs at h with hi2
          · rw [mem_singleton.mp h];exact ⟨hc2.trans (congrArg c6 (Fin.ext hi2.symm)),hb₂4⟩
          · simp at h
    rw [h4set]
    unfold k6N4
    by_cases hi1 : i.1=cb1 <;> by_cases hi2 : i.1=k6R2 cb2
    · rw [if_pos hi1,if_pos hi2,singleton_union,card_insert_of_notMem (by simp [Subtype.ext_iff,hne12]),card_singleton]
      simp only [Nat.beq_eq];rw [if_pos hi1,if_pos hi2]
    · rw [if_pos hi1,if_neg hi2,union_empty,card_singleton]
      simp only [Nat.beq_eq];rw [if_pos hi1,if_neg hi2]
    · rw [if_neg hi1,if_pos hi2,empty_union,card_singleton]
      simp only [Nat.beq_eq];rw [if_neg hi1,if_pos hi2]
    · rw [if_neg hi1,if_neg hi2,union_empty,card_empty]
      simp only [Nat.beq_eq];rw [if_neg hi1,if_neg hi2]
  have hex_3 : ∀ i : Fin 6,k6N4 cb1 cb2 i.1 < szs6 i.1→ ∃ C : ↑L3,c3 C=c6 i∧C.1.card=3:=by
    intro i hlt
    have hcard_lt : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4).card <
        (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i).card:=by
      change (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4).card < cSz6 c3 (c6 i)
      rw [hmem_n4 i,hsz6 i];exact hlt
    have hsub : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4) ⊆
        (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i):=fun B hB =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hB).2.1⟩
    obtain ⟨C,hC1,hC2⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun heq=>by rw [heq] at hcard_lt;omega⟩)
    have hCc : c3 C=c6 i:=(mem_filter.mp hC1).2
    have hCne4 : C.1.card≠4:=fun h4=>hC2 (mem_filter.mpr ⟨mem_univ _,hCc,h4⟩)
    have hCL : C.1∈L∧3≤ C.1.card:=(mL3i hL3_def).mp C.2
    have hCle4 : C.1.card≤ 4:=by
      by_cases h1 : C.1=b₁;rw [h1,hb₁4]
      by_cases h2 : C.1=b₂;rw [h2,hb₂4]
      exact (hrest3 C.1 hCL.1 h1 h2).trans (by omega)
    exact ⟨C,hCc,by omega⟩
  have hex_4 : ∀ i : Fin 6,0 < k6N4 cb1 cb2 i.1→ ∃ C : ↑L3,c3 C=c6 i∧C.1.card=4:=by
    intro i hpos
    rw [← hmem_n4 i] at hpos
    obtain ⟨C,hC⟩:=card_pos.mp hpos
    exact ⟨C,(mem_filter.mp hC).2.1,(mem_filter.mp hC).2.2⟩
  unfold k6CH at hch
  by_cases hab : a.1=b.1
  · simp [Nat.beq_eq,hab] at hch
  have hab' : c6 a≠c6 b:=fun h=>hab (congrArg Fin.val (hc6_inj h))
  simp only [Nat.beq_eq,hab,↓reduceIte] at hch
  by_cases ha2 : 2≤ szs6 a.1
  · simp only [Nat.ble_eq,ha2,↓reduceIte,Nat.blt_eq] at hch
    exact hhit1 (c6 a) (c6 b) hab' (by rw [hsz6 a];exact ha2) A hAa
      (by rw [hws6 a,hws6 b,hAs];exact hch)
  · simp only [Nat.ble_eq,ha2,↓reduceIte,Bool.or_eq_true,List.any_eq_true,List.mem_range,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Nat.blt_eq,Nat.beq_eq] at hch
    have ha1 : cSz6 c3 (c6 a)=1:=by have:=hsurj (c6 a);rw [hsz6 a] at *;omega
    rcases hch with ⟨d_nat,hd_lt,⟨⟨⟨hda,hdb⟩,hd2⟩,h34⟩⟩ | ⟨⟨⟨hs4,hb2⟩,hb3⟩,hwb3⟩
    · let d : Fin 6:=⟨d_nat,hd_lt⟩
      have hda' : c6 d≠c6 a:=fun h=>hda (congrArg Fin.val (hc6_inj h))
      have hdb' : c6 d≠c6 b:=fun h=>hdb (congrArg Fin.val (hc6_inj h))
      rcases h34 with ⟨hn3,hlt3⟩ | ⟨hn4,hlt4⟩
      · obtain ⟨C,hCd,hC3⟩:=hex_3 d hn3
        exact hhit2 (c6 a) (c6 b) (c6 d) hab' hda' hdb' ha1 (by rw [hsz6 d];exact hd2) A hAa C hCd
          (by rw [hC3,hAs,hws6 d,hws6 b];exact hlt3)
      · obtain ⟨C,hCd,hC4⟩:=hex_4 d hn4
        exact hhit2 (c6 a) (c6 b) (c6 d) hab' hda' hdb' ha1 (by rw [hsz6 d];exact hd2) A hAa C hCd
          (by rw [hC4,hAs,hws6 d,hws6 b];exact hlt4)
    · obtain ⟨C,hCb,hC3⟩:=hex_3 b hb3
      exact hhit3 (c6 a) (c6 b) hab' ha1 (by rw [hsz6 b];exact hb2) A hAa (hAs.trans hs4) C hCb hC3
        (by rw [hws6 b];exact hwb3)
private lemma k6PairHit_sound {L : Finset B13} {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (cb1 cb2 : ℕ) (hcb1_lt : cb1 < 6) (hcb2r_lt : k6R2 cb2 < 6)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,hcb1_lt⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,hcb2r_lt⟩)
    (szs6 ws6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hsurj : ∀ c : Fin 6,1≤ cSz6 c3 c)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 c3 a→ ∀ A : ↑L3,c3 A=a →
      cWt6 c3 a < cWt6 c3 b+A.1.card→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 d →
      ∀ A : ↑L3,c3 A=a→ ∀ C : ↑L3,c3 C=d →
      C.1.card*(cWt6 c3 d - C.1.card) < A.1.card*cWt6 c3 b →
      ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6),a≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 b →
      ∀ A : ↑L3,c3 A=a→ A.1.card=4→ ∀ C : ↑L3,c3 C=b→ C.1.card=3 →
      3 < cWt6 c3 b→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (c1 c2 : Fin 6) :
    k6PH szs6 ws6 (k6N4 cb1 cb2) c1.1 c2.1 ≤
      (cS c3 (c6 c1)∩cS c3 (c6 c2)).card:=by
  have hwc_eq : ∀ i : Fin 6,(cS c3 (c6 i)).card=ws6 i.1:=fun i=>by
    rw [cScW6 c3 hc3,hws6 i]
  have hlb0 : ws6 c1.1+ws6 c2.1 - 13≤ (cS c3 (c6 c1)∩cS c3 (c6 c2)).card:=by
    have hun:=card_union_add_card_inter (cS c3 (c6 c1)) (cS c3 (c6 c2))
    have hle13 : (cS c3 (c6 c1)∪cS c3 (c6 c2)).card≤ 13 :=
      (card_le_card (subset_univ _)).trans (by simp)
    rw [hwc_eq c1,hwc_eq c2] at hun;omega
  have hall_hit_le : ∀ (a b : Fin 6),
      k6AH szs6 ws6 (k6N4 cb1 cb2) a.1 b.1=true →
      szs6 a.1≤ (cS c3 (c6 a)∩cS c3 (c6 b)).card:=by
    intro a b hah
    unfold k6AH at hah
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,Nat.blt_eq,not_lt] at hah
    have hhitA : ∀ A∈Finset.univ.filter (fun B : ↑L3=>c3 B=c6 a),
        (A.1∩cS c3 (c6 b)).Nonempty:=by
      intro A hA
      have hAa : c3 A=c6 a:=(mem_filter.mp hA).2
      have hAL : A.1∈L∧3≤ A.1.card:=(mL3i hL3_def).mp A.2
      have hA34 : A.1.card=3∨A.1.card=4:=by
        by_cases h1 : A.1=b₁;right;rw [h1,hb₁4]
        by_cases h2 : A.1=b₂;right;rw [h2,hb₂4]
        left;have:=hrest3 A.1 hAL.1 h1 h2;omega
      have hch : k6CH szs6 ws6 (k6N4 cb1 cb2) a.1 b.1 A.1.card=true:=by
        rcases hA34 with h3 | h4
        · rw [h3]
          rcases hah.1 with hge | hok
          · exfalso
            obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
            have h4le : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 a∧B.1.card=4).card <
                cSz6 c3 (c6 a):=by
              refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun B hB =>
                mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hB).2.1⟩,fun heq=>?_⟩)
              have hAm : A∈Finset.univ.filter (fun B : ↑L3=>c3 B=c6 a∧B.1.card=4):=by
                rw [heq];exact hA
              have:=(mem_filter.mp hAm).2.2;omega
            have h4eq : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 a∧B.1.card=4).card =
                k6N4 cb1 cb2 a.1:=by
              have h4set : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 a∧B.1.card=4) =
                  (if a.1=cb1 then ({⟨b₁,h1⟩} : Finset (↑L3)) else ∅) ∪
                  (if a.1=k6R2 cb2 then ({⟨b₂,h2⟩} : Finset (↑L3)) else ∅):=by
                ext B;simp only [mem_filter,mem_univ,true_and,mem_union]
                constructor
                · rintro ⟨hBc,hB4⟩
                  have hBL : B.1∈L:=((mL3i hL3_def).mp B.2).1
                  by_cases hB1 : B.1=b₁
                  · left;have hBe : B=⟨b₁,h1⟩:=Subtype.ext hB1;subst hBe
                    have hi1 : a=⟨cb1,hcb1_lt⟩:=hc6_inj (hBc.symm.trans hc1)
                    rw [if_pos (congrArg Fin.val hi1)];exact mem_singleton_self _
                  · by_cases hB2 : B.1=b₂
                    · right;have hBe : B=⟨b₂,h2⟩:=Subtype.ext hB2;subst hBe
                      have hi2 : a=⟨k6R2 cb2,hcb2r_lt⟩:=hc6_inj (hBc.symm.trans hc2)
                      rw [if_pos (congrArg Fin.val hi2)];exact mem_singleton_self _
                    · have:=hrest3 B.1 hBL hB1 hB2;omega
                · intro h;rcases h with h | h
                  · split_ifs at h with hi1
                    · rw [mem_singleton.mp h];exact ⟨hc1.trans (congrArg c6 (Fin.ext hi1.symm)),hb₁4⟩
                    · simp at h
                  · split_ifs at h with hi2
                    · rw [mem_singleton.mp h];exact ⟨hc2.trans (congrArg c6 (Fin.ext hi2.symm)),hb₂4⟩
                    · simp at h
              rw [h4set];unfold k6N4
              by_cases hi1 : a.1=cb1 <;> by_cases hi2 : a.1=k6R2 cb2
              · rw [if_pos hi1,if_pos hi2,singleton_union,card_insert_of_notMem (by simp [Subtype.ext_iff,hne12]),card_singleton]
                simp only [Nat.beq_eq];rw [if_pos hi1,if_pos hi2]
              · rw [if_pos hi1,if_neg hi2,union_empty,card_singleton]
                simp only [Nat.beq_eq];rw [if_pos hi1,if_neg hi2]
              · rw [if_neg hi1,if_pos hi2,empty_union,card_singleton]
                simp only [Nat.beq_eq];rw [if_neg hi1,if_pos hi2]
              · rw [if_neg hi1,if_neg hi2,union_empty,card_empty]
                simp only [Nat.beq_eq];rw [if_neg hi1,if_neg hi2]
            rw [h4eq,hsz6 a] at h4le;omega
          · exact hok
        · rw [h4]
          rcases hah.2 with hle0 | hok
          · exfalso
            obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
            by_cases h1e : A.1=b₁
            · have hAe : A=⟨b₁,h1⟩:=Subtype.ext h1e;subst hAe
              have ha1 : a.1=cb1:=congrArg Fin.val (hc6_inj (hAa.symm.trans hc1))
              unfold k6N4 at hle0;simp only [Nat.beq_eq,ha1,↓reduceIte] at hle0;split_ifs at hle0 <;> omega
            · by_cases h2e : A.1=b₂
              · have hAe : A=⟨b₂,h2⟩:=Subtype.ext h2e;subst hAe
                have ha2 : a.1=k6R2 cb2:=congrArg Fin.val (hc6_inj (hAa.symm.trans hc2))
                unfold k6N4 at hle0;simp only [Nat.beq_eq,ha2,↓reduceIte] at hle0;split_ifs at hle0 <;> omega
              · have:=hrest3 A.1 hAL.1 h1e h2e;omega
          · exact hok
      obtain ⟨B,hBb,v,hv⟩:=k6CanHit_sound hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
        c3 c6 hc6_inj cb1 cb2 hcb1_lt hcb2r_lt hb₁c hb₂c szs6 ws6 hsz6 hws6 hsurj hhit1 hhit2 hhit3
        a b A.1.card A hAa rfl hch
      exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,mcS.mpr ⟨B,hBb,(mem_inter.mp hv).2⟩⟩⟩
    let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c6 a
    have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun A=>A.1∩cS c3 (c6 b)):=by
      intro A₁ h1 A₂ h2 hne
      show Disjoint _ _;rw [Finset.disjoint_left]
      intro v hv1 hv2
      have:=hc3 A₁ A₂ hne ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv1).1,(mem_inter.mp hv2).1⟩⟩
      exact this ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have hsub : cls.biUnion (fun A=>A.1∩cS c3 (c6 b)) ⊆
        cS c3 (c6 a)∩cS c3 (c6 b):=by
      intro v hv;obtain ⟨A,hA,hvA⟩:=mem_biUnion.mp hv
      exact mem_inter.mpr ⟨mcS.mpr ⟨A,(mem_filter.mp hA).2,(mem_inter.mp hvA).1⟩,(mem_inter.mp hvA).2⟩
    calc szs6 a.1=cls.card:=(hsz6 a).symm
      _=∑ _A∈cls,1:=by rw [sum_const,smul_eq_mul,mul_one]
      _≤ ∑ A∈cls,(A.1∩cS c3 (c6 b)).card:=sum_le_sum fun A hA=>card_pos.mpr (hhitA A hA)
      _=(cls.biUnion fun A=>A.1∩cS c3 (c6 b)).card:=(card_biUnion hdisj).symm
      _≤ (cS c3 (c6 a)∩cS c3 (c6 b)).card:=card_le_card hsub
  unfold k6PH
  by_cases h1 : k6AH szs6 ws6 (k6N4 cb1 cb2) c1.1 c2.1=true <;>
    by_cases h2 : k6AH szs6 ws6 (k6N4 cb1 cb2) c2.1 c1.1=true
  · simp only [h1,h2,↓reduceIte,max_le_iff]
    exact ⟨⟨hlb0,hall_hit_le c1 c2 h1⟩,by rw [inter_comm];exact hall_hit_le c2 c1 h2⟩
  · simp only [h1,h2,Bool.false_eq_true,↓reduceIte,max_le_iff]
    exact ⟨hlb0,hall_hit_le c1 c2 h1⟩
  · simp only [h1,h2,Bool.false_eq_true,↓reduceIte,max_le_iff]
    exact ⟨hlb0,by rw [inter_comm];exact hall_hit_le c2 c1 h2⟩
  · simp only [h1,h2,Bool.false_eq_true,↓reduceIte]
    exact hlb0
private lemma k6Pair_lt (p : ℕ) (hp : p < 15) :
    (k6Pr p).1 < (k6Pr p).2∧(k6Pr p).2 < 6:=by
  have : ∀ q < 15,(k6Pr q).1 < (k6Pr q).2∧(k6Pr q).2 < 6:=by decide
  exact this p hp
private lemma card_block_inter_colorSupp_le {L : Finset B13} {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 6) (b : B13) (hbL : b∈L)
    (c : Fin 6) (hnot : ∀ B : ↑L3,c3 B=c→ B.1≠b) :
    (b∩cS c3 c).card≤ cSz6 c3 c:=by
  let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c
  have hsub : b∩cS c3 c⊆cls.biUnion fun B=>b∩B.1:=by
    intro v hv
    obtain ⟨hvb,hvS⟩:=mem_inter.mp hv
    obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hBc⟩,mem_inter.mpr ⟨hvb,hvB⟩⟩
  calc (b∩cS c3 c).card
      ≤ (cls.biUnion fun B=>b∩B.1).card:=card_le_card hsub
    _≤ ∑ B∈cls,(b∩B.1).card:=card_biUnion_le
    _≤ ∑ _B∈cls,1:=sum_le_sum fun B hB =>
        hlin b hbL B.1 ((mL3i hL3_def).mp B.2).1 (hnot B (mem_filter.mp hB).2).symm
    _=cSz6 c3 c:=by rw [sum_const,smul_eq_mul,mul_one];rfl
private lemma card_colorSupp_inter_le {L : Finset B13} {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 6) (c1 c2 : Fin 6) (hne : c1≠c2) :
    (cS c3 c1∩cS c3 c2).card≤ cSz6 c3 c1*cSz6 c3 c2:=by
  let cls1:=Finset.univ.filter fun B : ↑L3=>c3 B=c1
  have hsub : cS c3 c1∩cS c3 c2⊆cls1.biUnion fun B=>B.1∩cS c3 c2:=by
    intro v hv
    obtain ⟨hv1,hv2⟩:=mem_inter.mp hv
    obtain ⟨B,hB1,hvB⟩:=mcS.mp hv1
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hB1⟩,mem_inter.mpr ⟨hvB,hv2⟩⟩
  calc (cS c3 c1∩cS c3 c2).card
      ≤ (cls1.biUnion fun B=>B.1∩cS c3 c2).card:=card_le_card hsub
    _≤ ∑ B∈cls1,(B.1∩cS c3 c2).card:=card_biUnion_le
    _≤ ∑ _B∈cls1,cSz6 c3 c2:=sum_le_sum fun B hB =>
        card_block_inter_colorSupp_le hL3_def hlin c3 B.1 ((mL3i hL3_def).mp B.2).1 c2
          fun B' hB' heq=>hne ((mem_filter.mp hB).2.symm.trans ((congrArg c3 (Subtype.ext heq)).symm.trans hB'))
    _=cSz6 c3 c1*cSz6 c3 c2:=by rw [sum_const,smul_eq_mul];rfl
set_option maxHeartbeats 6000000 in
private theorem hbase_k6_surj (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (L3c wl cb1 cb2 I : ℕ) (szs6 ws6 : ℕ→ ℕ)
    (hL3c : L3.card=L3c) (hwl : ws6 5=wl)
    (hcb1_lt : cb1 < 5) (hcb2r_lt : k6R2 cb2 < 6)
    (hcb2_valid : cb2=99∨cb2 < 5)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,hcb2r_lt⟩)
    (hI : (b₁∩b₂).card=I)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hsurj : ∀ c : Fin 6,1≤ cSz6 c3 c)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 c3 a→ ∀ A : ↑L3,c3 A=a →
      cWt6 c3 a < cWt6 c3 b+A.1.card→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 d →
      ∀ A : ↑L3,c3 A=a→ ∀ C : ↑L3,c3 C=d →
      C.1.card*(cWt6 c3 d - C.1.card) < A.1.card*cWt6 c3 b →
      ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6),a≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 b →
      ∀ A : ↑L3,c3 A=a→ A.1.card=4→ ∀ C : ↑L3,c3 C=b→ C.1.card=3 →
      3 < cWt6 c3 b→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (hout_d2 : ∀ v : Fin 13,v∉Vact→ v∉b₁∩b₂ →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 6 else 7)
    (useU01 hasStar useO10 : Bool) (o10c : ℕ)
    (hU01 : useU01=true →
      ((cS c3 (c6 5))∩((Finset.univ \ cS c3 (c6 0))∩(Finset.univ \ cS c3 (c6 1)))).card≤ 1)
    (rowD : ℕ→ K6TRow) (ty : Fin 13→ ℕ)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hsl : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c3 (c6 5) then 1 else 0)
    (hinC : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (c6 ⟨c.1,by omega⟩))
    (hb4id_cond : (Nat.beq cb2 99||!Nat.beq cb1 cb2)=true→ ∀ v∈Vact,
      ((rowD (ty v)).b4=1↔ v∈b₁)∧((rowD (ty v)).b4=2↔ v∈b₂))
    (hstar_card : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1)
    (ho10_card : useO10=true →
      1≤ (Vact.filter fun v=>(!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
        Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c)=true).card) :
    ∀ r : ℕ,∑ v∈Vact,k6BA cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c rowD r (ty v) ≤
      k6BB L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10 r:=by
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;rw [h1,hb₁4]
    by_cases h2 : b=b₂;rw [h2,hb₂4]
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hbL,hb4c⟩
      by_contra hne;push Not at hne
      have:=hrest3 b hbL hne.1 hne.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hI_le1 : I≤ 1:=hI ▸ hlin b₁ hb₁L b₂ hb₂L hne12
  have hwc_eq : ∀ i : Fin 6,(cS c3 (c6 i)).card=ws6 i.1:=fun i=>by
    rw [cScW6 c3 hc3,hws6 i]
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hin6 : ∀ v∈Vact,∀ c : Fin 6,k6I6 (rowD (ty v)) c.1=true↔ v∈cS c3 (c6 c):=by
    intro v hv c
    unfold k6I6
    by_cases h5 : c.1 < 5
    · simp only [Nat.blt_eq,h5,decide_true,↓reduceIte]
      have hce : c=⟨c.1,by omega⟩:=Fin.ext rfl
      rw [hce];exact hinC v hv ⟨c.1,h5⟩
    · have hc5 : c=5:=Fin.ext (by omega)
      subst hc5;simp only [Nat.blt_eq,show ¬(5 < 5) by omega,decide_false,Bool.false_eq_true,↓reduceIte,Nat.beq_eq,hsl v hv]
      split_ifs with h <;> simp [h]
  have hd3_sum_all : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=3*L3c+2:=by
    have hswap : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      simp only [card_filter];rw [sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [sum_boole,Nat.cast_id];congr 1;ext v;simp
    rw [hswap]
    have hb₁3 : b₁∈L3:=(mL3i hL3_def).mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=(mL3i hL3_def).mpr ⟨hb₂L,by omega⟩
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b=b₁∨b=b₂ then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      have hbm:=(mL3i hL3_def).mp hb
      by_cases h1 : b=b₁;simp [h1,hb₁4]
      by_cases h2 : b=b₂;simp [h2,hb₂4]
      have:=hrest3 b hbm.1 h1 h2;simp [h1,h2];omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,hL3c,mul_comm L3c 3]
    have h4cnt : ∑ b∈L3,(if b=b₁∨b=b₂ then 1 else 0)=2:=by
      rw [sum_boole,Nat.cast_id]
      have heq : L3.filter (fun b=>b=b₁∨b=b₂)={b₁,b₂}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun h=>h.2,fun h=>⟨by rcases h with rfl | rfl;exact hb₁3;exact hb₂3,h⟩⟩
      rw [heq,card_pair hne12]
    omega
  have hd4_sum_all : ∑ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=8:=by
    rw [hL4_eq]
    have hswap : ∑ v : Fin 13,(({b₁,b₂} : Finset B13).filter fun b=>v∈b).card =
        ∑ b∈({b₁,b₂} : Finset B13),b.card:=by
      simp only [card_filter];rw [sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [sum_boole,Nat.cast_id];congr 1;ext v;simp
    rw [hswap,sum_pair hne12,hb₁4,hb₂4]
  have hd4_eq_ind : ∀ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
      (if v∈b₁ then 1 else 0)+(if v∈b₂ then 1 else 0):=by
    intro v;rw [hL4_eq,card_filter,sum_pair hne12]
  have hin6_dec : ∀ v∈Vact,∀ c : Fin 6,
      k6I6 (rowD (ty v)) c.1=decide (v∈cS c3 (c6 c)):=by
    intro v hv c
    by_cases h : v∈cS c3 (c6 c)
    · rw [(hin6 v hv c).mpr h,decide_eq_true h]
    · rw [decide_eq_false h]
      cases h' : k6I6 (rowD (ty v)) c.1
      · rfl
      · exact absurd ((hin6 v hv c).mp h') h
  have hd3_eq_sum6 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card =
      ∑ c : Fin 6,if v∈cS c3 (c6 c) then 1 else 0:=by
    intro v
    have hbij : (L3.filter fun b=>v∈b).card =
        (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
      refine card_bij (fun b hb=>(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
        refine mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,hb3⟩,?_,hvb⟩⟩
        exact (hc6_bij.2 (c3 ⟨b,hb3⟩)).choose_spec.symm
      · intro a ha b hb heq
        obtain ⟨ha3,hva⟩:=mem_filter.mp ha;obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
        by_contra hab
        have hca:=(hc6_bij.2 (c3 ⟨a,ha3⟩)).choose_spec
        have hcb:=(hc6_bij.2 (c3 ⟨b,hb3⟩)).choose_spec
        rw [heq] at hca
        exact hc3 ⟨a,ha3⟩ ⟨b,hb3⟩ (fun h=>hab (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨hva,hvb⟩⟩ (hca.symm.trans hcb)
      · intro c hc
        obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
        refine ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,?_⟩
        exact hc6_inj ((hc6_bij.2 (c3 B)).choose_spec.trans hBc)
    rw [hbij,card_filter]
  have hd2_formula : ∀ v : Fin 13,
      (L.filter fun e=>e.card=2∧v∈e).card +
        2*(L3.filter fun b=>v∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
    intro v
    have h12:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def] at h12;omega
  have hVact_le13I : Vact.card+I≤ 13:=by
    have hdis:=card_union_of_disjoint hVact_disj
    have hle13 : (Vact∪(b₁∩b₂)).card≤ 13:=(card_le_card (subset_univ _)).trans (by simp)
    omega
  have hshared_d3 : ∀ v∈b₁∩b₂,2≤ (L3.filter fun b=>v∈b).card:=by
    intro v hv
    have hb₁3 : b₁∈L3:=(mL3i hL3_def).mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=(mL3i hL3_def).mpr ⟨hb₂L,by omega⟩
    have hsub : ({b₁,b₂} : Finset B13)⊆L3.filter (fun b=>v∈b):=by
      intro b hb;rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hb₁3,(mem_inter.mp hv).1⟩
      · rw [mem_singleton.mp hb2];exact mem_filter.mpr ⟨hb₂3,(mem_inter.mp hv).2⟩
    calc 2=({b₁,b₂} : Finset B13).card:=(card_pair hne12).symm
      _≤ _:=card_le_card hsub
  have hshared_d4 : ∀ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2:=by
    intro v hv;rw [hd4_eq_ind v,if_pos (mem_inter.mp hv).1,if_pos (mem_inter.mp hv).2]
  have hpair_hit : ∀ c1 c2 : Fin 6,
      k6PH szs6 ws6 (k6N4 cb1 cb2) c1.1 c2.1≤ (cS c3 (c6 c1)∩cS c3 (c6 c2)).card :=
    k6PairHit_sound hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 hc3 c6 hc6_inj
      cb1 cb2 (by omega) hcb2r_lt hb₁c hb₂c szs6 ws6 hsz6 hws6 hsurj hhit1 hhit2 hhit3
  have hcan_hit : ∀ (a b : Fin 6) (s : ℕ) (A : ↑L3),c3 A=c6 a→ A.1.card=s →
      k6CH szs6 ws6 (k6N4 cb1 cb2) a.1 b.1 s=true →
      ∃ B : ↑L3,c3 B=c6 b∧(A.1∩B.1).Nonempty :=
    k6CanHit_sound hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj
      cb1 cb2 (by omega) hcb2r_lt hb₁c hb₂c szs6 ws6 hsz6 hws6 hsurj hhit1 hhit2 hhit3
  have hout_card : (Finset.univ \ (b₁∪b₂)).card=5+I:=by
    have hun:=card_union_add_card_inter b₁ b₂
    rw [hb₁4,hb₂4,hI] at hun
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  intro r
  unfold k6BA k6BB k6AN k6BN
  dsimp only
  by_cases hr9 : r < 9
  · simp only [Nat.blt_eq,hr9,↓reduceIte]
    interval_cases r
    ·
      simp only [Nat.cast_one,Nat.cast_zero,sub_zero,sum_const,nsmul_eq_mul,mul_one];omega
    ·
      simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowD (ty v)).d3 : ℤ)=((∑ v∈Vact,(L3.filter fun b=>v∈b).card : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [hd3 v hv]
      have h2 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card+∑ v∈b₁∩b₂,(L3.filter fun b=>v∈b).card≤ 3*L3c+2:=by
        rw [← sum_union hVact_disj,← hd3_sum_all]
        exact sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : 2*I≤ ∑ v∈b₁∩b₂,(L3.filter fun b=>v∈b).card:=by
        calc 2*I=∑ _v∈b₁∩b₂,2:=by rw [sum_const,smul_eq_mul,hI,mul_comm]
          _≤ _:=sum_le_sum hshared_d3
      rw [h1];omega
    ·
      simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowD (ty v)).d4 : ℤ)=((∑ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [hd4 v hv]
      have h2 : ∑ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card +
          ∑ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ 8:=by
        rw [← sum_union hVact_disj,← hd4_sum_all]
        exact sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : ∑ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2*I:=by
        rw [sum_congr rfl hshared_d4,sum_const,smul_eq_mul,hI,mul_comm]
      rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,((5 : ℤ) - ((rowD (ty v)).d3 : ℤ)) =
          ((∑ v∈Vact,(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        rw [← hd3 v hv];have:=hd3_le5 v;omega
      have h2 : ∑ v∈Vact,(5 - (L3.filter fun b=>v∈b).card) ≤
          ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card):=sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card)+∑ v : Fin 13,(L3.filter fun b=>v∈b).card=65:=by
        rw [← sum_add_distrib]
        have : ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card+(L3.filter fun b=>v∈b).card)=∑ _v : Fin 13,5 :=
          sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
        rw [this,sum_const,card_univ,Fintype.card_fin];decide
      simp only [Nat.cast_ofNat];rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,((1 : ℤ) - ((rowD (ty v)).d4 : ℤ)) =
          ((Vact.filter fun v=>v∉b₁∪b₂).card : ℤ):=by
        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hdis : v∉b₁∩b₂:=disjoint_left.mp hVact_disj hv
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v)
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
        · exact absurd (mem_inter.mpr ⟨h1,h2⟩) hdis
        · simp [h1,h2] at hd4v ⊢;omega
        · simp [h1,h2] at hd4v ⊢;omega
        · simp [h1,h2] at hd4v ⊢;omega
      have hsub : Vact.filter (fun v=>v∉b₁∪b₂)⊆Finset.univ \ (b₁∪b₂) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hle:=(card_le_card hsub).trans (le_of_eq hout_card)
      simp only [Nat.cast_one,Nat.cast_zero,sub_zero];rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
          ((Vact.filter fun v=>v∉b₁∪b₂).card : ℤ):=by
        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v)
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂ <;> simp [Nat.beq_eq,hd4v,h1,h2]
      have hsub : Vact.filter (fun v=>v∉b₁∪b₂)⊆Finset.univ \ (b₁∪b₂) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hle:=(card_le_card hsub).trans (le_of_eq hout_card)
      change ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ ((5+I : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
      rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) =
          ((∑ v∈Vact.filter (fun v=>v∉b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum,sum_filter];refine sum_congr rfl fun v hv=>?_
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v)
        have h5:=hd3_le5 v
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · have hbeq0 : Nat.beq (rowD (ty v)).d4 0=true:=by simp [Nat.beq_eq,hd4v,h1,h2]
          have hnotu : v∉b₁∪b₂:=by simp [mem_union,h1,h2]
          rw [if_pos hbeq0,if_pos hnotu,← hd3 v hv]
          dsimp only;omega
      have hsub : Vact.filter (fun v=>v∉b₁∪b₂)⊆Finset.univ \ (b₁∪b₂) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hle_out : ∑ v∈Vact.filter (fun v=>v∉b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) ≤
          ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card):=sum_le_sum_of_subset hsub
      have hout_sum_eq : ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) +
          ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card=5*(5+I):=by
        rw [← sum_add_distrib]
        have : ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card+(L3.filter fun b=>v∈b).card) =
            ∑ _v∈Finset.univ \ (b₁∪b₂),5:=sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
        rw [this,sum_const,smul_eq_mul,hout_card,mul_comm]
      have hout_d3_ge : k6MOD szs6 ws6≤ ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card:=by
        have hswap : ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card =
            ∑ b∈L3,(b \ (b₁∪b₂)).card:=by
          simp only [card_filter];rw [sum_comm]
          refine sum_congr rfl fun b _=>?_
          rw [sum_boole,Nat.cast_id];congr 1;ext v;simp only [mem_filter,mem_sdiff,mem_univ,true_and,and_comm]
        rw [hswap]
        unfold k6MOD;rw [sNEq]
        have hfib : ∑ b∈L3,(b \ (b₁∪b₂)).card =
            ∑ c : Fin 6,∑ B∈Finset.univ.filter (fun B : ↑L3=>c3 B=c6 c),(B.1 \ (b₁∪b₂)).card:=by
          have h1 : ∑ b∈L3,(b \ (b₁∪b₂)).card=∑ B : ↑L3,(B.1 \ (b₁∪b₂)).card:=(sum_coe_sort L3 _).symm
          rw [h1]
          have h2:=Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ : Finset (↑L3)))
            (t:=(Finset.univ : Finset (Fin 6))) (g:=fun B : ↑L3=>(hc6_bij.2 (c3 B)).choose)
            (f:=fun B : ↑L3=>(B.1 \ (b₁∪b₂)).card) (fun _ _=>mem_univ _)
          rw [← h2];refine sum_congr rfl fun c _=>sum_congr (by ext B;simp only [mem_filter,mem_univ,true_and];exact ⟨fun h=>by rw [← h];exact (hc6_bij.2 (c3 B)).choose_spec.symm,fun h=>hc6_inj ((hc6_bij.2 (c3 B)).choose_spec.trans h)⟩) (fun _ _=>rfl)
        rw [hfib];refine sum_le_sum fun c _=>?_
        let cls:=Finset.univ.filter fun B : ↑L3=>c3 B=c6 c
        let cls3:=cls.filter fun B : ↑L3=>B.1.card=3
        let cls4:=cls.filter fun B : ↑L3=>B.1.card=4
        have h34_disj : Disjoint cls3 cls4:=disjoint_left.mpr fun B h3 h4=>by
          have:=(mem_filter.mp h3).2;have:=(mem_filter.mp h4).2;omega
        have h34_eq : cls=cls3∪cls4:=by
          ext B;simp only [cls3,cls4,mem_union,mem_filter]
          constructor
          · intro hB;have hBL:=(mL3i hL3_def).mp B.2
            by_cases h1 : B.1=b₁;right;exact ⟨hB,h1 ▸ hb₁4⟩
            by_cases h2 : B.1=b₂;right;exact ⟨hB,h2 ▸ hb₂4⟩
            left;exact ⟨hB,by have:=hrest3 B.1 hBL.1 h1 h2;omega⟩
          · rintro (⟨hB,_⟩ | ⟨hB,_⟩) <;> exact hB
        have hsz_split : cls3.card+cls4.card=szs6 c.1:=by
          rw [← card_union_of_disjoint h34_disj,← h34_eq];exact hsz6 c
        have hwt_split : 3*cls3.card+4*cls4.card=ws6 c.1:=by
          have hw:=hws6 c;unfold cWt6 at hw
          change ∑ B∈cls,B.1.card=ws6 c.1 at hw
          rw [h34_eq,sum_union h34_disj] at hw
          have s3 : ∑ B∈cls3,B.1.card=3*cls3.card:=by
            rw [sum_congr rfl fun B hB=>(mem_filter.mp hB).2,sum_const,smul_eq_mul,mul_comm]
          have s4 : ∑ B∈cls4,B.1.card=4*cls4.card:=by
            rw [sum_congr rfl fun B hB=>(mem_filter.mp hB).2,sum_const,smul_eq_mul,mul_comm]
          omega
        have hn4c_eq : ws6 c.1 - 3*szs6 c.1=cls4.card:=by omega
        have hn3c_eq : szs6 c.1 - (ws6 c.1 - 3*szs6 c.1)=cls3.card:=by omega
        dsimp only;rw [hn3c_eq,hn4c_eq]
        have hB_ge : ∀ B∈cls3,1+cls4.card≤ (B.1 \ (b₁∪b₂)).card:=by
          intro B hB
          have hBcls : c3 B=c6 c:=(mem_filter.mp (mem_filter.mp hB).1).2
          have hB3 : B.1.card=3:=(mem_filter.mp hB).2
          have hBL : B.1∈L:=((mL3i hL3_def).mp B.2).1
          have hBne1 : B.1≠b₁:=fun h=>by rw [h,hb₁4] at hB3;omega
          have hBne2 : B.1≠b₂:=fun h=>by rw [h,hb₂4] at hB3;omega
          have hi1 : (B.1∩b₁).card≤ if (∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 c) then 0 else 1:=by
            split_ifs with hc1
            · obtain ⟨h1,hc1e⟩:=hc1
              have hdis : B.1∩b₁=∅:=by
                by_contra hne;exact hc3 B ⟨b₁,h1⟩ (fun h=>hBne1 (congrArg Subtype.val h))
                  (Finset.nonempty_iff_ne_empty.mpr hne) (hBcls.trans hc1e.symm)
              rw [hdis,card_empty]
            · exact hlin B.1 hBL b₁ hb₁L hBne1
          have hi2 : (B.1∩b₂).card≤ if (∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 c) then 0 else 1:=by
            split_ifs with hc2
            · obtain ⟨h2,hc2e⟩:=hc2
              have hdis : B.1∩b₂=∅:=by
                by_contra hne;exact hc3 B ⟨b₂,h2⟩ (fun h=>hBne2 (congrArg Subtype.val h))
                  (Finset.nonempty_iff_ne_empty.mpr hne) (hBcls.trans hc2e.symm)
              rw [hdis,card_empty]
            · exact hlin B.1 hBL b₂ hb₂L hBne2
          have hcls4_eq : cls4.card=(if (∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 c) then 1 else 0) +
              (if (∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 c) then 1 else 0):=by
            obtain ⟨h1,_⟩:=hb₁c;obtain ⟨h2,_⟩:=hb₂c
            have heq4 : cls4=(if c3 ⟨b₁,h1⟩=c6 c then ({⟨b₁,h1⟩} : Finset (↑L3)) else ∅) ∪
                (if c3 ⟨b₂,h2⟩=c6 c then ({⟨b₂,h2⟩} : Finset (↑L3)) else ∅):=by
              ext X;simp only [cls4,cls,mem_filter,mem_univ,true_and,mem_union]
              constructor
              · rintro ⟨hXc,hX4⟩
                have hXL : X.1∈L:=((mL3i hL3_def).mp X.2).1
                by_cases hX1 : X.1=b₁
                · left;have : X=⟨b₁,h1⟩:=Subtype.ext hX1;subst this;simp [hXc]
                · by_cases hX2 : X.1=b₂
                  · right;have : X=⟨b₂,h2⟩:=Subtype.ext hX2;subst this;simp [hXc]
                  · have:=hrest3 X.1 hXL hX1 hX2;omega
              · intro h;rcases h with h | h
                · split_ifs at h with hc1
                  · rw [mem_singleton.mp h];exact ⟨hc1,hb₁4⟩
                  · simp at h
                · split_ifs at h with hc2
                  · rw [mem_singleton.mp h];exact ⟨hc2,hb₂4⟩
                  · simp at h
            rw [heq4]
            by_cases hc1 : c3 ⟨b₁,h1⟩=c6 c <;> by_cases hc2 : c3 ⟨b₂,h2⟩=c6 c
            · rw [if_pos hc1,if_pos hc2,singleton_union,card_insert_of_notMem (by simp [Subtype.ext_iff,hne12]),card_singleton,
                if_pos ⟨h1,hc1⟩,if_pos ⟨h2,hc2⟩]
            · rw [if_pos hc1,if_neg hc2,union_empty,card_singleton,
                if_pos ⟨h1,hc1⟩,if_neg (by rintro ⟨_,h⟩;exact hc2 h)]
            · rw [if_neg hc1,if_pos hc2,empty_union,card_singleton,
                if_neg (by rintro ⟨_,h⟩;exact hc1 h),if_pos ⟨h2,hc2⟩]
            · rw [if_neg hc1,if_neg hc2,union_empty,card_empty,
                if_neg (by rintro ⟨_,h⟩;exact hc1 h),if_neg (by rintro ⟨_,h⟩;exact hc2 h)]
          have hinter_le : (B.1∩(b₁∪b₂)).card≤ (B.1∩b₁).card+(B.1∩b₂).card:=by
            rw [inter_union_distrib_left];exact card_union_le _ _
          have hsdiff:=card_sdiff_add_card_inter B.1 (b₁∪b₂)
          split_ifs at hi1 hi2 hcls4_eq <;> omega
        calc cls3.card*(1+cls4.card)=∑ _B∈cls3,(1+cls4.card):=by rw [sum_const,smul_eq_mul]
          _≤ ∑ B∈cls3,(B.1 \ (b₁∪b₂)).card:=sum_le_sum hB_ge
          _≤ ∑ B∈cls,(B.1 \ (b₁∪b₂)).card:=sum_le_sum_of_subset (filter_subset _ _)
      change ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
          ((5*(5+I) : ℕ) : ℤ) - ((k6MOD szs6 ws6 : ℕ) : ℤ)
      rw [h1];omega
    ·
      change ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - 5)≤ ((6*L3c : ℕ) : ℤ) - ((53+I : ℕ) : ℤ)
      have hV : ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - 5) =
          ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5) :=
        sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv]
      rw [hV]
      have htot : ∑ v : Fin 13,(((2*(L3.filter fun b=>v∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5) =
          (6*(L3c : ℤ)) - 53:=by
        rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
        have hsum_nat : ∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)=6*L3c+12:=by
          rw [sum_add_distrib,← mul_sum,hd3_sum_all,hd4_sum_all];omega
        rw [← Nat.cast_sum,hsum_nat];push_cast;ring
      have hcompl : ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5) +
          ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5) =
          (6*(L3c : ℤ)) - 53:=by
        rw [← sum_union (disjoint_sdiff),union_sdiff_of_subset (subset_univ Vact),htot]
      have hge_I : (I : ℤ)≤ ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5):=by
        have hterm : ∀ v∈Finset.univ \ Vact,
            (if v∈b₁∩b₂ then (1 : ℤ) else 0) ≤
              (((2*(L3.filter fun b=>v∈b).card +
                ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) - 5):=by
          intro v hv
          have hv_nV : v∉Vact:=(mem_sdiff.mp hv).2
          by_cases hsh : v∈b₁∩b₂
          · rw [if_pos hsh];have:=hshared_d3 v hsh;have:=hshared_d4 v hsh;omega
          · rw [if_neg hsh];have h12:=hd2_formula v;have ho:=hout_d2 v hv_nV hsh
            split_ifs at ho <;> omega
        have hsub : b₁∩b₂⊆Finset.univ \ Vact:=fun v hv =>
          mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hVact_disj hv⟩
        calc (I : ℤ)=((b₁∩b₂).card : ℤ):=by rw [hI]
          _=∑ v∈Finset.univ \ Vact,(if v∈b₁∩b₂ then (1 : ℤ) else 0):=by
              rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub]
          _≤ _:=sum_le_sum hterm
      push_cast at hcompl hge_I ⊢;linarith
    ·
      change ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - ((5+(rowD (ty v)).sl : ℕ) : ℤ)) ≤
          ((6*L3c : ℕ) : ℤ) - ((53+wl+(if Nat.beq cb2 99 then 0 else I) : ℕ) : ℤ)
      have hV : ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - ((5+(rowD (ty v)).sl : ℕ) : ℤ)) =
          ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)) :=
        sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv,hsl v hv]
      rw [hV]
      have htot : ∑ v : Fin 13,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)) =
          (6*(L3c : ℤ)) - (53+(wl : ℤ)):=by
        rw [sum_sub_distrib]
        have hs1 : ∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)=6*L3c+12:=by
          rw [sum_add_distrib,← mul_sum,hd3_sum_all,hd4_sum_all];omega
        have hs2 : ∑ v : Fin 13,(5+if v∈cS c3 (c6 5) then 1 else 0)=65+wl:=by
          rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_boole,Nat.cast_id]
          have h5 : (Finset.univ.filter fun v : Fin 13=>v∈cS c3 (c6 5))=cS c3 (c6 5):=by
            ext v;simp
          rw [h5,hwc_eq 5];change 13 • 5+ws6 5=65+wl;rw [hwl];rfl
        rw [← Nat.cast_sum,← Nat.cast_sum,hs1,hs2];push_cast;ring
      have hcompl : ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)) +
          ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)) =
          (6*(L3c : ℤ)) - (53+(wl : ℤ)):=by
        rw [← sum_union (disjoint_sdiff),union_sdiff_of_subset (subset_univ Vact),htot]
      have hge_rhs : ((if Nat.beq cb2 99 then 0 else I : ℕ) : ℤ) ≤
          ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)):=by
        have hterm : ∀ v∈Finset.univ \ Vact,
            (if (!Nat.beq cb2 99&&decide (v∈b₁∩b₂))=true then (1 : ℤ) else 0) ≤
              (((2*(L3.filter fun b=>v∈b).card +
                ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
                ((5+(if v∈cS c3 (c6 5) then 1 else 0) : ℕ) : ℤ)):=by
          intro v hv
          have hv_nV : v∉Vact:=(mem_sdiff.mp hv).2
          by_cases hsh : v∈b₁∩b₂
          · have hd3v:=hshared_d3 v hsh;have hd4v:=hshared_d4 v hsh
            by_cases h99 : cb2=99
            · have hb99 : Nat.beq cb2 99=true:=Nat.beq_eq.mpr h99
              simp only [hb99,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
              split_ifs <;> omega
            · have hb99 : Nat.beq cb2 99=false:=by cases h : Nat.beq cb2 99;rfl;exact absurd (Nat.beq_eq.mp h) h99
              simp only [hb99,Bool.not_false,Bool.true_and,decide_eq_true hsh,↓reduceIte]
              by_cases hv5 : v∈cS c3 (c6 5)
              ·
                obtain ⟨B5,hB5c,hvB5⟩:=mcS.mp hv5
                obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
                have hcb2_lt5 : k6R2 cb2 < 5:=by unfold k6R2;simp [Nat.beq_eq,h99];omega
                have hB5_ne1 : B5.1≠b₁:=fun h=>by
                  have : c6 5=c6 ⟨cb1,by omega⟩:=hB5c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc1)
                  have:=congrArg Fin.val (hc6_inj this);dsimp at this;omega
                have hB5_ne2 : B5.1≠b₂:=fun h=>by
                  have : c6 5=c6 ⟨k6R2 cb2,hcb2r_lt⟩:=hB5c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc2)
                  have:=congrArg Fin.val (hc6_inj this);dsimp at this;omega
                have hsub3 : ({b₁,b₂,B5.1} : Finset B13)⊆L3.filter (fun b=>v∈b):=by
                  intro b hb
                  rcases mem_insert.mp hb with rfl | hb'
                  · exact mem_filter.mpr ⟨h1,(mem_inter.mp hsh).1⟩
                  · rcases mem_insert.mp hb' with rfl | hb''
                    · exact mem_filter.mpr ⟨h2,(mem_inter.mp hsh).2⟩
                    · rw [mem_singleton.mp hb''];exact mem_filter.mpr ⟨B5.2,hvB5⟩
                have hc3_ge : 3≤ (L3.filter fun b=>v∈b).card:=by
                  have hc3e : ({b₁,b₂,B5.1} : Finset B13).card=3:=by
                    rw [card_insert_of_notMem (by simp [hne12,hB5_ne1.symm]),card_pair hB5_ne2.symm]
                  exact hc3e ▸ card_le_card hsub3
                rw [if_pos hv5];omega
              · rw [if_neg hv5];omega
          · simp only [hsh,decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
            have h12:=hd2_formula v;have ho:=hout_d2 v hv_nV hsh
            split_ifs at ho ⊢ <;> omega
        have hsub : b₁∩b₂⊆Finset.univ \ Vact:=fun v hv =>
          mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hVact_disj hv⟩
        by_cases h99 : cb2=99
        · have hb99 : Nat.beq cb2 99=true:=Nat.beq_eq.mpr h99
          simp only [hb99,↓reduceIte,Nat.cast_zero]
          calc (0 : ℤ)=∑ _v∈Finset.univ \ Vact,(0 : ℤ):=by simp
            _≤ _:=sum_le_sum fun v hv=>by simpa [hb99] using hterm v hv
        · have hb99 : Nat.beq cb2 99=false:=by cases h : Nat.beq cb2 99;rfl;exact absurd (Nat.beq_eq.mp h) h99
          simp only [hb99,↓reduceIte]
          calc (I : ℤ)=((b₁∩b₂).card : ℤ):=by rw [hI]
            _=∑ v∈Finset.univ \ Vact,(if v∈b₁∩b₂ then (1 : ℤ) else 0):=by
                rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub]
            _≤ _:=sum_le_sum fun v hv=>by
                simpa [hb99] using hterm v hv
      push_cast at hcompl hge_rhs ⊢;linarith
  · simp only [Nat.blt_eq,hr9,↓reduceIte]
    by_cases hr15 : r < 15
    ·
      simp only [Nat.blt_eq,hr15,↓reduceIte]
      let cf : Fin 6:=⟨r - 9,by omega⟩
      have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if k6I6 (rowD (ty v)) cf.1 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) =
          ((∑ v∈Vact.filter (fun v=>v∈cS c3 (c6 cf)),(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum,sum_filter];refine sum_congr rfl fun v hv=>?_
        have h5:=hd3_le5 v
        by_cases hvc : v∈cS c3 (c6 cf)
        · rw [if_pos ((hin6 v hv cf).mpr hvc),if_pos hvc,← hd3 v hv];dsimp only;omega
        · have hnf : k6I6 (rowD (ty v)) cf.1=false:=by
            cases h : k6I6 (rowD (ty v)) cf.1;rfl;exact absurd ((hin6 v hv cf).mp h) hvc
          rw [hnf];simp [hvc]
      have hsub : Vact.filter (fun v=>v∈cS c3 (c6 cf))⊆cS c3 (c6 cf) :=
        fun v hv=>(mem_filter.mp hv).2
      have hle_Sc : ∑ v∈Vact.filter (fun v=>v∈cS c3 (c6 cf)),(5 - (L3.filter fun b=>v∈b).card) ≤
          ∑ v∈cS c3 (c6 cf),(5 - (L3.filter fun b=>v∈b).card):=sum_le_sum_of_subset hsub
      have hSc_add : ∑ v∈cS c3 (c6 cf),(5 - (L3.filter fun b=>v∈b).card) +
          ∑ v∈cS c3 (c6 cf),(L3.filter fun b=>v∈b).card=5*ws6 cf.1:=by
        rw [← sum_add_distrib]
        have : ∑ v∈cS c3 (c6 cf),(5 - (L3.filter fun b=>v∈b).card+(L3.filter fun b=>v∈b).card) =
            ∑ _v∈cS c3 (c6 cf),5:=sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
        rw [this,sum_const,smul_eq_mul,hwc_eq cf,mul_comm]
      have hSc_d3_ge : ws6 cf.1+k6HS szs6 ws6 (k6N4 cb1 cb2) cf.1 ≤
          ∑ v∈cS c3 (c6 cf),(L3.filter fun b=>v∈b).card:=by
        have hsum_eq : ∑ v∈cS c3 (c6 cf),(L3.filter fun b=>v∈b).card =
            ∑ c' : Fin 6,(cS c3 (c6 cf)∩cS c3 (c6 c')).card:=by
          have hpt : ∀ v∈cS c3 (c6 cf),(L3.filter fun b=>v∈b).card =
              ∑ c' : Fin 6,if v∈cS c3 (c6 c') then 1 else 0:=fun v _=>hd3_eq_sum6 v
          rw [sum_congr rfl hpt,sum_comm]
          refine sum_congr rfl fun c' _=>?_
          rw [sum_boole,Nat.cast_id,filter_mem_eq_inter]
        rw [hsum_eq,← add_sum_erase Finset.univ _ (mem_univ cf),inter_self,hwc_eq cf]
        unfold k6HS;rw [sNEq,← add_sum_erase Finset.univ _ (mem_univ cf)]
        simp only [Nat.beq_refl,↓reduceIte,zero_add]
        have hrest : ∑ x∈Finset.univ.erase cf,(if Nat.beq x.1 cf.1 then 0 else k6PH szs6 ws6 (k6N4 cb1 cb2) cf.1 x.1) ≤
            ∑ x∈Finset.univ.erase cf,(cS c3 (c6 cf)∩cS c3 (c6 x)).card:=by
          refine sum_le_sum fun x hx=>?_
          have hne : x.1≠cf.1:=fun h=>(mem_erase.mp hx).1 (Fin.ext h)
          simp only [Nat.beq_eq,hne,↓reduceIte];exact hpair_hit cf x
        omega
      change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if k6I6 (rowD (ty v)) cf.1 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
          ((4*ws6 cf.1 : ℕ) : ℤ) - ((k6HS szs6 ws6 (k6N4 cb1 cb2) cf.1 : ℕ) : ℤ)
      rw [h1];omega
    · simp only [Nat.blt_eq,hr15,↓reduceIte]
      by_cases hr15e : r=15
      ·
        subst hr15e;simp only [Nat.beq_refl,↓reduceIte]
        cases hu : useU01
        · simp
        · simp only [Bool.true_and,↓reduceIte,Nat.cast_one,Nat.cast_zero,sub_zero]
          have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).sl 1&&!(rowD (ty v)).inC 0&&!(rowD (ty v)).inC 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                ((if Nat.beq (rowD (ty v)).sl 1&&!(rowD (ty v)).inC 0&&!(rowD (ty v)).inC 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
              ((Vact.filter fun v=>v∈cS c3 (c6 5)∧v∉cS c3 (c6 0)∧v∉cS c3 (c6 1)).card : ℤ):=by
            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
            have hs5:=hin6 v hv 5;unfold k6I6 at hs5
            simp only [Nat.blt_eq,show ¬(5 < 5) by omega,decide_false,Bool.false_eq_true,↓reduceIte] at hs5
            have hs0:=hinC v hv 0;have hs1:=hinC v hv 1
            simp only [Fin.val_zero] at hs0;simp only [Fin.val_one] at hs1
            have b5 : Nat.beq (rowD (ty v)).sl 1=decide (v∈cS c3 (c6 5)):=by
              rw [hsl v hv];by_cases h : v∈cS c3 (c6 5) <;> simp [h] <;> decide
            have b0 : (rowD (ty v)).inC 0=decide (v∈cS c3 (c6 0)):=by
              by_cases h : v∈cS c3 (c6 0)
              · rw [hs0.mpr h,decide_eq_true h]
              · cases h' : (rowD (ty v)).inC 0;simp [h];exact absurd (hs0.mp h') h
            have b1 : (rowD (ty v)).inC 1=decide (v∈cS c3 (c6 1)):=by
              by_cases h : v∈cS c3 (c6 1)
              · rw [hs1.mpr h,decide_eq_true h]
              · cases h' : (rowD (ty v)).inC 1;simp [h];exact absurd (hs1.mp h') h
            rw [b5,b0,b1]
            by_cases h5 : v∈cS c3 (c6 5) <;> by_cases h0 : v∈cS c3 (c6 0) <;> by_cases h1v : v∈cS c3 (c6 1) <;>
              simp [h5,h0,h1v]
          have hsub : Vact.filter (fun v=>v∈cS c3 (c6 5)∧v∉cS c3 (c6 0)∧v∉cS c3 (c6 1)) ⊆
              (cS c3 (c6 5))∩((Finset.univ \ cS c3 (c6 0))∩(Finset.univ \ cS c3 (c6 1))):=by
            intro v hv;obtain ⟨_,h5,h0,h1v⟩:=mem_filter.mp hv
            exact mem_inter.mpr ⟨h5,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h0⟩,mem_sdiff.mpr ⟨mem_univ _,h1v⟩⟩⟩
          have hle:=(card_le_card hsub).trans (hU01 hu)
          rw [h1];omega
      · simp only [Nat.beq_eq,hr15e,↓reduceIte]
        by_cases hr28 : r < 28
        ·
          simp only [Nat.blt_eq,hr28,↓reduceIte]
          let cf : Fin 6:=⟨(r - 16) / 2,by omega⟩
          by_cases hsub0 : (r - 16) % 2=0
          · simp only [Nat.beq_eq,hsub0,↓reduceIte]
            have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                  ((if k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                ((Vact.filter fun v=>v∈cS c3 (c6 cf)).card : ℤ):=by
              rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
              by_cases hc : v∈cS c3 (c6 cf)
              · rw [if_pos ((hin6 v hv cf).mpr hc),if_pos hc];dsimp only;simp
              · have hnf : k6I6 (rowD (ty v)) cf.1=false:=by
                  cases h : k6I6 (rowD (ty v)) cf.1;rfl;exact absurd ((hin6 v hv cf).mp h) hc
                rw [hnf];simp [hc]
            have hcard_le : (Vact.filter fun v=>v∈cS c3 (c6 cf)).card +
                (if (Nat.beq cb2 99||!Nat.beq cb1 cb2)&&(Nat.beq cf.1 cb1||Nat.beq cf.1 (k6R2 cb2)) then I else 0)≤ ws6 cf.1:=by
              split_ifs with hsp
              · simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hsp
                have hsh_sub : b₁∩b₂⊆cS c3 (c6 cf):=by
                  intro v hv
                  rcases hsp.2 with h1 | h2
                  · obtain ⟨hb1,hc1⟩:=hb₁c
                    exact mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (congrArg c6 (Fin.ext h1.symm)),(mem_inter.mp hv).1⟩
                  · obtain ⟨hb2,hc2⟩:=hb₂c
                    exact mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (congrArg c6 (Fin.ext h2.symm)),(mem_inter.mp hv).2⟩
                have hdis : Disjoint (Vact.filter fun v=>v∈cS c3 (c6 cf)) (b₁∩b₂) :=
                  disjoint_of_subset_left (filter_subset _ _) hVact_disj
                have hun_sub : (Vact.filter fun v=>v∈cS c3 (c6 cf))∪(b₁∩b₂)⊆cS c3 (c6 cf) :=
                  union_subset (fun _ hv=>(mem_filter.mp hv).2) hsh_sub
                have hle:=card_le_card hun_sub
                rw [card_union_of_disjoint hdis,hI,hwc_eq cf] at hle;exact hle
              · have hle:=card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf))⊆cS c3 (c6 cf) from fun _ hv=>(mem_filter.mp hv).2)
                rw [hwc_eq cf] at hle;omega
            change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                  ((if k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                (ws6 cf.1 : ℤ) - ((if (Nat.beq cb2 99||!Nat.beq cb1 cb2)&&(Nat.beq cf.1 cb1||Nat.beq cf.1 (k6R2 cb2)) then I else 0 : ℕ) : ℤ)
            rw [h1];omega
          · simp only [Nat.beq_eq,hsub0,↓reduceIte]
            have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℤ) -
                  ((if k6I6 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℤ)) =
                ((Vact.filter fun v=>v∉cS c3 (c6 cf)).card : ℤ):=by
              rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
              by_cases hc : v∈cS c3 (c6 cf)
              · rw [if_pos ((hin6 v hv cf).mpr hc),if_neg (not_not.mpr hc)];dsimp only;simp
              · have hnf : k6I6 (rowD (ty v)) cf.1=false:=by
                  cases h : k6I6 (rowD (ty v)) cf.1;rfl;exact absurd ((hin6 v hv cf).mp h) hc
                rw [hnf];simp [hc]
            have hsub : Vact.filter (fun v=>v∉cS c3 (c6 cf))⊆Finset.univ \ cS c3 (c6 cf) :=
              fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
            have hle:=card_le_card hsub
            rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hwc_eq cf] at hle
            have hle13 : ws6 cf.1≤ 13:=by rw [← hwc_eq cf];exact (card_le_card (subset_univ _)).trans (by simp)
            change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℤ) -
                  ((if k6I6 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℤ))≤ (13 : ℤ) - (ws6 cf.1 : ℤ)
            rw [h1];omega
        · simp only [Nat.blt_eq,hr28,↓reduceIte]
          by_cases hr88 : r < 88
          ·
            simp only [Nat.blt_eq,hr88,↓reduceIte]
            let p:=(r - 28) / 4
            have hp : p < 15:=by omega
            have hplt:=k6Pair_lt p hp
            let c1 : Fin 6:=⟨(k6Pr p).1,by omega⟩
            let c2 : Fin 6:=⟨(k6Pr p).2,hplt.2⟩
            have hc12 : c1≠c2:=fun h=>by have:=congrArg Fin.val h;dsimp [c1,c2] at this;omega
            have hc12' : c6 c1≠c6 c2:=fun h=>hc12 (hc6_inj h)
            have hinter_le : (cS c3 (c6 c1)∩cS c3 (c6 c2)).card≤ szs6 c1.1*szs6 c2.1:=by
              rw [← hsz6 c1,← hsz6 c2];exact card_colorSupp_inter_le hL3_def hlin c3 (c6 c1) (c6 c2) hc12'
            have hsub_cases : (r - 28) % 4=0∨(r - 28) % 4=1∨(r - 28) % 4=2∨(r - 28) % 4=3:=by omega
            rcases hsub_cases with hs | hs | hs | hs
            ·
              simp only [hs]
              have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) c1.1&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                    ((if k6I6 (rowD (ty v)) c1.1&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                  ((Vact.filter fun v=>v∈cS c3 (c6 c1)∧v∈cS c3 (c6 c2)).card : ℤ):=by
                rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                have b1:=hin6_dec v hv c1
                have b2:=hin6_dec v hv c2
                by_cases h1v : v∈cS c3 (c6 c1) <;> by_cases h2v : v∈cS c3 (c6 c2) <;> simp [b1,b2,h1v,h2v]
              have hle : (Vact.filter fun v=>v∈cS c3 (c6 c1)∧v∈cS c3 (c6 c2)).card +
                  (if (Nat.beq cb2 99||!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 (k6R2 cb2) then I else 0) ≤
                  szs6 c1.1*szs6 c2.1:=by
                split_ifs with hsp
                · simp only [Bool.and_eq_true,Nat.beq_eq] at hsp
                  obtain ⟨hb1,hc1⟩:=hb₁c;obtain ⟨hb2,hc2⟩:=hb₂c
                  have hsh_sub : b₁∩b₂⊆cS c3 (c6 c1)∩cS c3 (c6 c2):=fun v hv =>
                    mem_inter.mpr ⟨mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (congrArg c6 (Fin.ext hsp.1.2.symm)),(mem_inter.mp hv).1⟩,
                                   mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (congrArg c6 (Fin.ext hsp.2.symm)),(mem_inter.mp hv).2⟩⟩
                  have hdis : Disjoint (Vact.filter fun v=>v∈cS c3 (c6 c1)∧v∈cS c3 (c6 c2)) (b₁∩b₂) :=
                    disjoint_of_subset_left (filter_subset _ _) hVact_disj
                  have hun_sub : (Vact.filter fun v=>v∈cS c3 (c6 c1)∧v∈cS c3 (c6 c2))∪(b₁∩b₂) ⊆
                      cS c3 (c6 c1)∩cS c3 (c6 c2) :=
                    union_subset (fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2) hsh_sub
                  have hc:=(card_le_card hun_sub).trans hinter_le
                  rw [card_union_of_disjoint hdis,hI] at hc;exact hc
                · have hc:=(card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 c1)∧v∈cS c3 (c6 c2)) ⊆
                      cS c3 (c6 c1)∩cS c3 (c6 c2) from fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2)).trans hinter_le
                  omega
              change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) c1.1&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                    ((if k6I6 (rowD (ty v)) c1.1&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                  ((szs6 c1.1*szs6 c2.1 : ℕ) : ℤ) - ((if (Nat.beq cb2 99||!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 (k6R2 cb2) then I else 0 : ℕ) : ℤ)
              rw [h1];omega
            ·
              simp only [hs]
              have h1 : ∑ v∈Vact,(((if (!k6I6 (rowD (ty v)) c1.1)&&(!k6I6 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                    ((if (!k6I6 (rowD (ty v)) c1.1)&&(!k6I6 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                  ((Vact.filter fun v=>v∉cS c3 (c6 c1)∧v∉cS c3 (c6 c2)).card : ℤ):=by
                rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                have b1:=hin6_dec v hv c1
                have b2:=hin6_dec v hv c2
                by_cases h1v : v∈cS c3 (c6 c1) <;> by_cases h2v : v∈cS c3 (c6 c2) <;> simp [b1,b2,h1v,h2v]
              have hsub : Vact.filter (fun v=>v∉cS c3 (c6 c1)∧v∉cS c3 (c6 c2)) ⊆
                  Finset.univ \ (cS c3 (c6 c1)∪cS c3 (c6 c2)):=fun v hv =>
                mem_sdiff.mpr ⟨mem_univ _,by simp [mem_union,(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
              have hc:=card_le_card hsub
              have hun:=card_union_add_card_inter (cS c3 (c6 c1)) (cS c3 (c6 c2))
              rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
              rw [hwc_eq c1,hwc_eq c2] at hun
              have hle13 : (cS c3 (c6 c1)∪cS c3 (c6 c2)).card≤ 13 :=
                (card_le_card (subset_univ _)).trans (by simp)
              change ∑ v∈Vact,(((if (!k6I6 (rowD (ty v)) c1.1)&&(!k6I6 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                    ((if (!k6I6 (rowD (ty v)) c1.1)&&(!k6I6 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                  ((13+szs6 c1.1*szs6 c2.1 : ℕ) : ℤ) - ((ws6 c1.1+ws6 c2.1 : ℕ) : ℤ)
              rw [h1];omega
            ·
              simp only [hs]
              let hlb:=k6PH szs6 ws6 (k6N4 cb1 cb2) c1.1 c2.1
              by_cases hh : 0 < hlb
              · have h1 : ∑ v∈Vact,(((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                    ((Vact.filter fun v=>v∈cS c3 (c6 c1)∧v∉cS c3 (c6 c2)).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have b1:=hin6_dec v hv c1
                  have b2:=hin6_dec v hv c2
                  by_cases h1v : v∈cS c3 (c6 c1) <;> by_cases h2v : v∈cS c3 (c6 c2) <;> simp [Nat.blt_eq,hh,b1,b2,h1v,h2v]
                have hsub : Vact.filter (fun v=>v∈cS c3 (c6 c1)∧v∉cS c3 (c6 c2)) ⊆
                    cS c3 (c6 c1) \ cS c3 (c6 c2):=fun v hv=>mem_sdiff.mpr (mem_filter.mp hv).2
                have hc:=card_le_card hsub
                have hsd:=card_sdiff_add_card_inter (cS c3 (c6 c1)) (cS c3 (c6 c2))
                have hph:=hpair_hit c1 c2
                rw [hwc_eq c1] at hsd
                change ∑ v∈Vact,(((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                    (((if 0 < hlb then (ws6 c1.1,hlb) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) - (((if 0 < hlb then (ws6 c1.1,hlb) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                rw [h1,if_pos hh];dsimp only;omega
              · have hnf : Nat.blt 0 hlb=false:=by cases h : Nat.blt 0 hlb;rfl;exact absurd (Nat.blt_eq.mp h) hh
                change ∑ v∈Vact,(((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&k6I6 (rowD (ty v)) c1.1&&!k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                    (((if 0 < hlb then (ws6 c1.1,hlb) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) - (((if 0 < hlb then (ws6 c1.1,hlb) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                simp [hnf,hh]
            ·
              simp only [hs]
              let hlb:=k6PH szs6 ws6 (k6N4 cb1 cb2) c1.1 c2.1
              by_cases hh : 0 < hlb
              · have h1 : ∑ v∈Vact,(((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                    ((Vact.filter fun v=>v∉cS c3 (c6 c1)∧v∈cS c3 (c6 c2)).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have b1:=hin6_dec v hv c1
                  have b2:=hin6_dec v hv c2
                  by_cases h1v : v∈cS c3 (c6 c1) <;> by_cases h2v : v∈cS c3 (c6 c2) <;> simp [Nat.blt_eq,hh,b1,b2,h1v,h2v]
                have hsub : Vact.filter (fun v=>v∉cS c3 (c6 c1)∧v∈cS c3 (c6 c2)) ⊆
                    cS c3 (c6 c2) \ cS c3 (c6 c1):=fun v hv=>mem_sdiff.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩
                have hc:=card_le_card hsub
                have hsd:=card_sdiff_add_card_inter (cS c3 (c6 c2)) (cS c3 (c6 c1))
                have hph:=hpair_hit c1 c2
                rw [hwc_eq c2,inter_comm] at hsd
                change ∑ v∈Vact,(((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                    (((if 0 < hlb then (ws6 c2.1,hlb) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) - (((if 0 < hlb then (ws6 c2.1,hlb) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                rw [h1,if_pos hh];dsimp only;omega
              · have hnf : Nat.blt 0 hlb=false:=by cases h : Nat.blt 0 hlb;rfl;exact absurd (Nat.blt_eq.mp h) hh
                change ∑ v∈Vact,(((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.blt 0 hlb&&(!k6I6 (rowD (ty v)) c1.1)&&k6I6 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                    (((if 0 < hlb then (ws6 c2.1,hlb) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) - (((if 0 < hlb then (ws6 c2.1,hlb) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                simp [hnf,hh]
          · simp only [Nat.blt_eq,hr88,↓reduceIte]
            by_cases hr140 : r < 140
            ·
              simp only [Nat.blt_eq,hr140,↓reduceIte]
              by_cases hsp : (Nat.beq cb2 99||!Nat.beq cb1 cb2)=true
              · have hb4id:=hb4id_cond hsp
                have hb1_dec : ∀ v∈Vact,Nat.beq (rowD (ty v)).b4 1=decide (v∈b₁):=fun v hv=>by
                  by_cases hm : v∈b₁
                  · rw [Nat.beq_eq.mpr ((hb4id v hv).1.mpr hm),decide_eq_true hm]
                  · rw [decide_eq_false hm];cases h : Nat.beq (rowD (ty v)).b4 1;rfl;exact absurd ((hb4id v hv).1.mp (Nat.beq_eq.mp h)) hm
                have hb2_dec : ∀ v∈Vact,Nat.beq (rowD (ty v)).b4 2=decide (v∈b₂):=fun v hv=>by
                  by_cases hm : v∈b₂
                  · rw [Nat.beq_eq.mpr ((hb4id v hv).2.mpr hm),decide_eq_true hm]
                  · rw [decide_eq_false hm];cases h : Nat.beq (rowD (ty v)).b4 2;rfl;exact absurd ((hb4id v hv).2.mp (Nat.beq_eq.mp h)) hm
                simp only [hsp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
                have hcb1_ne_cb2r : cb1≠k6R2 cb2:=by
                  unfold k6R2;simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
                    ne_eq,Nat.beq_eq] at hsp ⊢
                  rcases hsp with h99 | hne
                  · rw [if_pos h99];omega
                  · rcases hcb2_valid with rfl | hlt
                    · rw [if_pos rfl];omega
                    · rw [if_neg (by omega)];exact hne
                by_cases hr92 : r < 92
                · simp only [Nat.blt_eq,hr92,↓reduceIte]
                  have hr92c : r - 88=0∨r - 88=1∨r - 88=2∨r - 88=3:=by omega
                  rcases hr92c with hs | hs | hs | hs <;> simp only [hs]
                  ·
                    have h1 : ∑ v∈Vact,(((if (rowD (ty v)).b4=1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if (rowD (ty v)).b4=1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∈b₁).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have h:=(hb4id v hv).1;by_cases hm : v∈b₁ <;> simp [h,hm]
                    have hdis : Disjoint (Vact.filter fun v=>v∈b₁) (b₁∩b₂):=disjoint_of_subset_left (filter_subset _ _) hVact_disj
                    have hun : (Vact.filter fun v=>v∈b₁)∪(b₁∩b₂)⊆b₁:=union_subset (fun _ hv=>(mem_filter.mp hv).2) inter_subset_left
                    have hc:=card_le_card hun;rw [card_union_of_disjoint hdis,hI,hb₁4] at hc
                    rw [h1];omega
                  ·
                    have h1 : ∑ v∈Vact,(((if (rowD (ty v)).b4=2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if (rowD (ty v)).b4=2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∈b₂).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have h:=(hb4id v hv).2;by_cases hm : v∈b₂ <;> simp [h,hm]
                    have hdis : Disjoint (Vact.filter fun v=>v∈b₂) (b₁∩b₂):=disjoint_of_subset_left (filter_subset _ _) hVact_disj
                    have hun : (Vact.filter fun v=>v∈b₂)∪(b₁∩b₂)⊆b₂:=union_subset (fun _ hv=>(mem_filter.mp hv).2) inter_subset_right
                    have hc:=card_le_card hun;rw [card_union_of_disjoint hdis,hI,hb₂4] at hc
                    rw [h1];omega
                  ·
                    have h1 : ∑ v∈Vact,(((if !Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if !Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∉b₁).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have h:=hb1_dec v hv;by_cases hm : v∈b₁ <;> simp [h,hm]
                    have hc:=card_le_card (show Vact.filter (fun v=>v∉b₁)⊆Finset.univ \ b₁ from fun _ hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
                    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hb₁4] at hc
                    rw [h1];simp only [Nat.cast_zero,sub_zero];omega
                  ·
                    have h1 : ∑ v∈Vact,(((if !Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if !Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∉b₂).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have h:=hb2_dec v hv;by_cases hm : v∈b₂ <;> simp [h,hm]
                    have hc:=card_le_card (show Vact.filter (fun v=>v∉b₂)⊆Finset.univ \ b₂ from fun _ hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
                    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hb₂4] at hc
                    rw [h1];simp only [Nat.cast_zero,sub_zero];omega
                · simp only [Nat.blt_eq,hr92,↓reduceIte]
                  let cf : Fin 6:=⟨(r - 92) / 8,by omega⟩
                  have hb₁_inter_le : cf.1≠cb1→ (b₁∩cS c3 (c6 cf)).card≤ szs6 cf.1:=by
                    intro hne;rw [← hsz6 cf]
                    refine card_block_inter_colorSupp_le hL3_def hlin c3 b₁ hb₁L (c6 cf) fun B hBc heq=>?_
                    obtain ⟨h1,hc1⟩:=hb₁c
                    have : c6 cf=c6 ⟨cb1,by omega⟩:=hBc.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hc1)
                    exact hne (congrArg Fin.val (hc6_inj this))
                  have hb₂_inter_le : cf.1≠k6R2 cb2→ (b₂∩cS c3 (c6 cf)).card≤ szs6 cf.1:=by
                    intro hne;rw [← hsz6 cf]
                    refine card_block_inter_colorSupp_le hL3_def hlin c3 b₂ hb₂L (c6 cf) fun B hBc heq=>?_
                    obtain ⟨h2,hc2⟩:=hb₂c
                    have : c6 cf=c6 ⟨k6R2 cb2,hcb2r_lt⟩:=hBc.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hc2)
                    exact hne (congrArg Fin.val (hc6_inj this))
                  have hml_b1 : cf.1≠cb1→ (Vact.filter fun v=>v∉b₁∧v∉cS c3 (c6 cf)).card+ws6 cf.1≤ 9+szs6 cf.1:=by
                    intro hne
                    have hsub : Vact.filter (fun v=>v∉b₁∧v∉cS c3 (c6 cf))⊆Finset.univ \ (b₁∪cS c3 (c6 cf)) :=
                      fun v hv=>mem_sdiff.mpr ⟨mem_univ _,by simp [mem_union,(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
                    have hc:=card_le_card hsub
                    have hun:=card_union_add_card_inter b₁ (cS c3 (c6 cf))
                    have hi:=hb₁_inter_le hne
                    have hle13 : (b₁∪cS c3 (c6 cf)).card≤ 13:=(card_le_card (subset_univ _)).trans (by simp)
                    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
                    rw [hb₁4,hwc_eq cf] at hun;omega
                  have hml_b2 : cf.1≠k6R2 cb2→ (Vact.filter fun v=>v∉b₂∧v∉cS c3 (c6 cf)).card+ws6 cf.1≤ 9+szs6 cf.1:=by
                    intro hne
                    have hsub : Vact.filter (fun v=>v∉b₂∧v∉cS c3 (c6 cf))⊆Finset.univ \ (b₂∪cS c3 (c6 cf)) :=
                      fun v hv=>mem_sdiff.mpr ⟨mem_univ _,by simp [mem_union,(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
                    have hc:=card_le_card hsub
                    have hun:=card_union_add_card_inter b₂ (cS c3 (c6 cf))
                    have hi:=hb₂_inter_le hne
                    have hle13 : (b₂∪cS c3 (c6 cf)).card≤ 13:=(card_le_card (subset_univ _)).trans (by simp)
                    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
                    rw [hb₂4,hwc_eq cf] at hun;omega
                  have hsub8 : (r - 92) % 8=0∨(r - 92) % 8=1∨(r - 92) % 8=2∨(r - 92) % 8=3∨
                      (r - 92) % 8=4∨(r - 92) % 8=5∨(r - 92) % 8=6∨(r - 92) % 8=7:=by omega
                  by_cases hc1e : cf.1=cb1
                  · have hc1' : (r - 92) / 8=cb1:=hc1e
                    have hbc1 : Nat.beq ((r - 92) / 8) cb1=true:=Nat.beq_eq.mpr hc1e
                    simp only [if_pos hc1',if_pos hbc1]
                    rcases hsub8 with hs | hs | hs | hs | hs | hs | hs | hs <;> simp only [hs]
                    ·
                      have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                          ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∉b₁).card : ℤ):=by
                        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                        have b1:=hin6_dec v hv cf
                        have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                      obtain ⟨hb1,hc1⟩:=hb₁c
                      have hb1_sub : b₁⊆cS c3 (c6 cf):=fun v hv =>
                        mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (congrArg c6 (Fin.ext hc1e.symm)),hv⟩
                      have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∉b₁)⊆cS c3 (c6 cf) \ b₁ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                      have hsd:=card_sdiff_add_card_inter (cS c3 (c6 cf)) b₁
                      rw [inter_eq_right.mpr hb1_sub,hwc_eq cf,hb₁4] at hsd
                      change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (ws6 cf.1 : ℤ) - ((4 : ℕ) : ℤ)
                      rw [h1];omega
                    ·
                      have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                          ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₂).card : ℤ):=by
                        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                        have b1:=hin6_dec v hv cf
                        have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                      obtain ⟨hb1,hc1⟩:=hb₁c
                      have hsh_sub : b₁∩b₂⊆b₂∩cS c3 (c6 cf):=fun v hv =>
                        mem_inter.mpr ⟨(mem_inter.mp hv).2,mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (congrArg c6 (Fin.ext hc1e.symm)),(mem_inter.mp hv).1⟩⟩
                      have hdis : Disjoint (Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₂) (b₁∩b₂) :=
                        disjoint_of_subset_left (filter_subset _ _) hVact_disj
                      have hun : (Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₂)∪(b₁∩b₂)⊆b₂∩cS c3 (c6 cf) :=
                        union_subset (fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩) hsh_sub
                      have hc:=(card_le_card hun).trans (hb₂_inter_le (hc1e.symm ▸ hcb1_ne_cb2r))
                      rw [card_union_of_disjoint hdis,hI] at hc
                      change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs6 cf.1 : ℤ) - (I : ℤ)
                      rw [h1];omega
                    · simp
                    ·
                      have h1 : ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                          ((Vact.filter fun v=>v∉b₂∧v∉cS c3 (c6 cf)).card : ℤ):=by
                        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                        have b1:=hin6_dec v hv cf
                        have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                      have hle:=hml_b2 (hc1e.symm ▸ hcb1_ne_cb2r)
                      change ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                            ((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                          ((9+szs6 cf.1 : ℕ) : ℤ) - (ws6 cf.1 : ℤ)
                      rw [h1];omega
                    · simp
                    · simp
                    · simp
                    · simp
                  · have hc1' : (r - 92) / 8≠cb1:=hc1e
                    have hbc1 : ¬ (Nat.beq ((r - 92) / 8) cb1=true):=fun h=>hc1e (Nat.beq_eq.mp h)
                    simp only [if_neg hc1',if_neg hbc1]
                    by_cases hc2e : cf.1=k6R2 cb2
                    · have hc2' : (r - 92) / 8=k6R2 cb2:=hc2e
                      have hbc2 : Nat.beq ((r - 92) / 8) (k6R2 cb2)=true:=Nat.beq_eq.mpr hc2e
                      simp only [if_pos hc2',if_pos hbc2]
                      rcases hsub8 with hs | hs | hs | hs | hs | hs | hs | hs <;> simp only [hs]
                      ·
                        have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₁).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                        obtain ⟨hb2,hc2⟩:=hb₂c
                        have hsh_sub : b₁∩b₂⊆b₁∩cS c3 (c6 cf):=fun v hv =>
                          mem_inter.mpr ⟨(mem_inter.mp hv).1,mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (congrArg c6 (Fin.ext hc2e.symm)),(mem_inter.mp hv).2⟩⟩
                        have hdis : Disjoint (Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₁) (b₁∩b₂) :=
                          disjoint_of_subset_left (filter_subset _ _) hVact_disj
                        have hun : (Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₁)∪(b₁∩b₂)⊆b₁∩cS c3 (c6 cf) :=
                          union_subset (fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩) hsh_sub
                        have hc:=(card_le_card hun).trans (hb₁_inter_le hc1e)
                        rw [card_union_of_disjoint hdis,hI] at hc
                        change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs6 cf.1 : ℤ) - (I : ℤ)
                        rw [h1];omega
                      ·
                        have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∉b₂).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                        obtain ⟨hb2,hc2⟩:=hb₂c
                        have hb2_sub : b₂⊆cS c3 (c6 cf):=fun v hv =>
                          mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (congrArg c6 (Fin.ext hc2e.symm)),hv⟩
                        have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∉b₂)⊆cS c3 (c6 cf) \ b₂ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                        have hsd:=card_sdiff_add_card_inter (cS c3 (c6 cf)) b₂
                        rw [inter_eq_right.mpr hb2_sub,hwc_eq cf,hb₂4] at hsd
                        change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (ws6 cf.1 : ℤ) - ((4 : ℕ) : ℤ)
                        rw [h1];omega
                      ·
                        have h1 : ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∉b₁∧v∉cS c3 (c6 cf)).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                        have hle:=hml_b1 hc1e
                        change ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                            ((9+szs6 cf.1 : ℕ) : ℤ) - (ws6 cf.1 : ℤ)
                        rw [h1];omega
                      · simp
                      · simp
                      · simp
                      · simp
                      · simp
                    ·
                      have hc2' : (r - 92) / 8≠k6R2 cb2:=hc2e
                      have hbc2 : ¬ (Nat.beq ((r - 92) / 8) (k6R2 cb2)=true):=fun h=>hc2e (Nat.beq_eq.mp h)
                      simp only [if_neg hc2',if_neg hbc2]
                      rcases hsub8 with hs | hs | hs | hs | hs | hs | hs | hs <;> simp only [hs]
                      ·
                        have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₁).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                        have hc:=(card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∈b₁)⊆b₁∩cS c3 (c6 cf) from fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩)).trans (hb₁_inter_le hc1e)
                        change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs6 cf.1 : ℤ) - ((0 : ℕ) : ℤ)
                        rw [h1];omega
                      ·
                        have h1 : ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∈b₂).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                        have hc:=(card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∈b₂)⊆b₂∩cS c3 (c6 cf) from fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩)).trans (hb₂_inter_le hc2e)
                        change ∑ v∈Vact,(((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if k6I6 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs6 cf.1 : ℤ) - ((0 : ℕ) : ℤ)
                        rw [h1];omega
                      ·
                        have h1 : ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∉b₁∧v∉cS c3 (c6 cf)).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                        have hle:=hml_b1 hc1e
                        change ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 1)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                            ((9+szs6 cf.1 : ℕ) : ℤ) - (ws6 cf.1 : ℤ)
                        rw [h1];omega
                      ·
                        have h1 : ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                            ((Vact.filter fun v=>v∉b₂∧v∉cS c3 (c6 cf)).card : ℤ):=by
                          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                          have b1:=hin6_dec v hv cf
                          have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                        have hle:=hml_b2 hc2e
                        change ∑ v∈Vact,(((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                              ((if (!Nat.beq (rowD (ty v)).b4 2)&&(!k6I6 (rowD (ty v)) cf.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                            ((9+szs6 cf.1 : ℕ) : ℤ) - (ws6 cf.1 : ℤ)
                        rw [h1];omega
                      ·
                        cases hch : k6CH szs6 ws6 (k6N4 cb1 cb2) cb1 cf.1 4
                        · simp
                        · obtain ⟨hb1,hc1⟩:=hb₁c
                          obtain ⟨B,hBc,x,hx⟩:=hcan_hit ⟨cb1,by omega⟩ cf 4 ⟨b₁,hb1⟩ hc1 hb₁4 hch
                          have hne : (cS c3 (c6 cf)∩b₁).Nonempty :=
                            ⟨x,mem_inter.mpr ⟨mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩,(mem_inter.mp hx).1⟩⟩
                          have hpos:=card_pos.mpr hne
                          have h1 : ∑ v∈Vact,(((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                              ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∉b₁).card : ℤ):=by
                            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                            have b1:=hin6_dec v hv cf
                            have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                          have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∉b₁)⊆cS c3 (c6 cf) \ b₁ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                          have hsd:=card_sdiff_add_card_inter (cS c3 (c6 cf)) b₁
                          rw [hwc_eq cf] at hsd
                          change ∑ v∈Vact,(((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                              (((if true=true then (ws6 cf.1,1) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                              (((if true=true then (ws6 cf.1,1) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                          rw [h1];simp only [↓reduceIte,Nat.cast_one];omega
                      ·
                        cases hch : k6CH szs6 ws6 (k6N4 cb1 cb2) cb1 cf.1 4
                        · simp
                        · obtain ⟨hb1,hc1⟩:=hb₁c
                          obtain ⟨B,hBc,x,hx⟩:=hcan_hit ⟨cb1,by omega⟩ cf 4 ⟨b₁,hb1⟩ hc1 hb₁4 hch
                          have hne : (b₁∩cS c3 (c6 cf)).Nonempty :=
                            ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩⟩⟩
                          have hpos:=card_pos.mpr hne
                          have h1 : ∑ v∈Vact,(((if true&&Nat.beq (rowD (ty v)).b4 1&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&Nat.beq (rowD (ty v)).b4 1&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                              ((Vact.filter fun v=>v∈b₁∧v∉cS c3 (c6 cf)).card : ℤ):=by
                            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                            have b1:=hin6_dec v hv cf
                            have h4:=hb1_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                          have hc:=card_le_card (show Vact.filter (fun v=>v∈b₁∧v∉cS c3 (c6 cf))⊆b₁ \ cS c3 (c6 cf) from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                          have hsd:=card_sdiff_add_card_inter b₁ (cS c3 (c6 cf))
                          rw [hb₁4] at hsd
                          change ∑ v∈Vact,(((if true&&Nat.beq (rowD (ty v)).b4 1&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&Nat.beq (rowD (ty v)).b4 1&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                              (((if true=true then (3,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                              (((if true=true then (3,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                          rw [h1];simp only [↓reduceIte,Nat.cast_zero,sub_zero];omega
                      ·
                        cases hch : k6CH szs6 ws6 (k6N4 cb1 cb2) (k6R2 cb2) cf.1 4
                        · simp
                        · obtain ⟨hb2,hc2⟩:=hb₂c
                          obtain ⟨B,hBc,x,hx⟩:=hcan_hit ⟨k6R2 cb2,hcb2r_lt⟩ cf 4 ⟨b₂,hb2⟩ hc2 hb₂4 hch
                          have hne : (cS c3 (c6 cf)∩b₂).Nonempty :=
                            ⟨x,mem_inter.mpr ⟨mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩,(mem_inter.mp hx).1⟩⟩
                          have hpos:=card_pos.mpr hne
                          have h1 : ∑ v∈Vact,(((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                              ((Vact.filter fun v=>v∈cS c3 (c6 cf)∧v∉b₂).card : ℤ):=by
                            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                            have b1:=hin6_dec v hv cf
                            have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                          have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c3 (c6 cf)∧v∉b₂)⊆cS c3 (c6 cf) \ b₂ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                          have hsd:=card_sdiff_add_card_inter (cS c3 (c6 cf)) b₂
                          rw [hwc_eq cf] at hsd
                          change ∑ v∈Vact,(((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&k6I6 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                              (((if true=true then (ws6 cf.1,1) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                              (((if true=true then (ws6 cf.1,1) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                          rw [h1];simp only [↓reduceIte,Nat.cast_one];omega
                      ·
                        cases hch : k6CH szs6 ws6 (k6N4 cb1 cb2) (k6R2 cb2) cf.1 4
                        · simp
                        · obtain ⟨hb2,hc2⟩:=hb₂c
                          obtain ⟨B,hBc,x,hx⟩:=hcan_hit ⟨k6R2 cb2,hcb2r_lt⟩ cf 4 ⟨b₂,hb2⟩ hc2 hb₂4 hch
                          have hne : (b₂∩cS c3 (c6 cf)).Nonempty :=
                            ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩⟩⟩
                          have hpos:=card_pos.mpr hne
                          have h1 : ∑ v∈Vact,(((if true&&Nat.beq (rowD (ty v)).b4 2&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&Nat.beq (rowD (ty v)).b4 2&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                              ((Vact.filter fun v=>v∈b₂∧v∉cS c3 (c6 cf)).card : ℤ):=by
                            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                            have b1:=hin6_dec v hv cf
                            have h4:=hb2_dec v hv;by_cases hvc : v∈cS c3 (c6 cf) <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                          have hc:=card_le_card (show Vact.filter (fun v=>v∈b₂∧v∉cS c3 (c6 cf))⊆b₂ \ cS c3 (c6 cf) from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                          have hsd:=card_sdiff_add_card_inter b₂ (cS c3 (c6 cf))
                          rw [hb₂4] at hsd
                          change ∑ v∈Vact,(((if true&&Nat.beq (rowD (ty v)).b4 2&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                                ((if true&&Nat.beq (rowD (ty v)).b4 2&&!k6I6 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                              (((if true=true then (3,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                              (((if true=true then (3,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)
                          rw [h1];simp only [↓reduceIte,Nat.cast_zero,sub_zero];omega
              · have hnf : (Nat.beq cb2 99||!Nat.beq cb1 cb2)=false:=by
                  cases h : (Nat.beq cb2 99||!Nat.beq cb1 cb2);rfl;exact absurd h hsp
                simp [hnf]
            · simp only [Nat.blt_eq,hr140,↓reduceIte]
              by_cases hr140e : r=140
              ·
                subst hr140e;simp only [Nat.beq_refl,↓reduceIte]
                cases hs : hasStar
                · simp
                · have h1 : ∑ v∈Vact,(((if true&&(rowD (ty v)).isS then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                        ((if true&&(rowD (ty v)).isS then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                      ((Vact.filter fun v=>(rowD (ty v)).isS=true).card : ℤ):=by
                    rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v _=>?_
                    cases (rowD (ty v)).isS <;> simp
                  rw [h1,hstar_card hs];simp
              · simp only [Nat.beq_eq,hr140e,↓reduceIte]
                by_cases hr141e : r=141
                ·
                  subst hr141e;simp only [Nat.beq_refl,↓reduceIte]
                  cases hs : hasStar
                  · simp
                  · have h1 : ∑ v∈Vact,(((if true&&(rowD (ty v)).isS then (0,1) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if true&&(rowD (ty v)).isS then (0,1) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                        -((Vact.filter fun v=>(rowD (ty v)).isS=true).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum,← sum_neg_distrib];refine sum_congr rfl fun v _=>?_
                      cases (rowD (ty v)).isS <;> simp
                    rw [h1,hstar_card hs];simp
                · simp only [Nat.beq_eq,hr141e,↓reduceIte]
                  by_cases hr142e : r=142
                  ·
                    subst hr142e;simp only [Nat.beq_refl,↓reduceIte]
                    cases ho : useO10
                    · simp
                    · have h1 : ∑ v∈Vact,(((if true&&!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
                            Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c then (0,1) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if true&&!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
                            Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c then (0,1) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                          -((Vact.filter fun v=>(!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
                            Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c)=true).card : ℤ):=by
                        rw [card_filter,Nat.cast_sum,← sum_neg_distrib];refine sum_congr rfl fun v _=>?_
                        cases h : (!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
                          Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c) <;> simp [h]
                      have hge:=ho10_card ho
                      rw [h1];simp only [↓reduceIte,Nat.cast_zero,Nat.cast_one,zero_sub];omega
                  · simp [Nat.beq_eq,hr142e]
private def mask5Of (P : Fin 5→ Prop) [DecidablePred P] : ℕ :=
  (if P 0 then 1 else 0)+(if P 1 then 2 else 0)+(if P 2 then 4 else 0) +
  (if P 3 then 8 else 0)+(if P 4 then 16 else 0)
private def pop5 (m : ℕ) : ℕ :=
  (if Nat.testBit m 0 then 1 else 0)+(if Nat.testBit m 1 then 1 else 0) +
  (if Nat.testBit m 2 then 1 else 0)+(if Nat.testBit m 3 then 1 else 0) +
  (if Nat.testBit m 4 then 1 else 0)
private lemma mask5Of_lt (P : Fin 5→ Prop) [DecidablePred P] : mask5Of P < 32:=by
  unfold mask5Of;split_ifs <;> omega
private lemma testBit_mask5Of (P : Fin 5→ Prop) [DecidablePred P] (c : Fin 5) :
    Nat.testBit (mask5Of P) c.1=true↔ P c:=by
  unfold mask5Of
  fin_cases c <;>
  · by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;> by_cases h4 : P 4 <;>
      (simp [h0,h1,h2,h3,h4];try decide)
private lemma pop5_mask5Of (P : Fin 5→ Prop) [DecidablePred P] :
    pop5 (mask5Of P)=(Finset.univ.filter fun c : Fin 5=>P c).card:=by
  unfold pop5
  have hcard : (Finset.univ.filter fun c : Fin 5=>P c).card =
      ∑ c : Fin 5,if P c then 1 else 0:=by rw [card_filter]
  rw [hcard,Fin.sum_univ_five]
  have htb : ∀ c : Fin 5,(if Nat.testBit (mask5Of P) c.1=true then 1 else 0)=if P c then 1 else 0:=fun c=>by
    by_cases hp : P c
    · rw [if_pos ((testBit_mask5Of P c).mpr hp),if_pos hp]
    · have hnf : Nat.testBit (mask5Of P) c.1=false:=by
        cases h : Nat.testBit (mask5Of P) c.1;rfl;exact absurd ((testBit_mask5Of P c).mp h) hp
      rw [hnf];simp [hp]
  have h0:=htb 0;have h1:=htb 1;have h2:=htb 2;have h3:=htb 3;have h4:=htb 4
  change (if Nat.testBit (mask5Of P) (0 : Fin 5).1=true then 1 else 0)+(if Nat.testBit (mask5Of P) (1 : Fin 5).1=true then 1 else 0)+(if Nat.testBit (mask5Of P) (2 : Fin 5).1=true then 1 else 0)+(if Nat.testBit (mask5Of P) (3 : Fin 5).1=true then 1 else 0)+(if Nat.testBit (mask5Of P) (4 : Fin 5).1=true then 1 else 0)=_
  rw [h0,h1,h2,h3,h4]
private lemma d3_eq_color_count_k6 {L3 : Finset B13}
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6) (v : Fin 13) :
    (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)).card +
      (if v∈cS c3 (c6 5) then 1 else 0):=by
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hcard6 : (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
    refine card_bij (fun b hb=>(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
    · intro b hb
      have hspec:=(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
      exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,hspec.symm,(mem_filter.mp hb).2⟩⟩
    · intro b1 hb1 b2 hb2 heq
      have h1:=(hc6_bij.2 (c3 ⟨b1,(mem_filter.mp hb1).1⟩)).choose_spec
      have h2:=(hc6_bij.2 (c3 ⟨b2,(mem_filter.mp hb2).1⟩)).choose_spec
      have hceq : c3 ⟨b1,(mem_filter.mp hb1).1⟩=c3 ⟨b2,(mem_filter.mp hb2).1⟩ :=
        h1.symm.trans ((congrArg c6 heq).trans h2)
      by_contra hne
      exact hc3 ⟨b1,(mem_filter.mp hb1).1⟩ ⟨b2,(mem_filter.mp hb2).1⟩
        (fun h=>hne (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨(mem_filter.mp hb1).2,(mem_filter.mp hb2).2⟩⟩ hceq
    · intro c hc
      obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
      refine ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,?_⟩
      exact hc6_inj ((hc6_bij.2 (c3 B)).choose_spec.trans hBc)
  rw [hcard6,card_filter,Fin.sum_univ_six,card_filter,Fin.sum_univ_five]
  rfl
private def k6Bn (szs6 ws6 : ℕ→ ℕ) (cb1 cb2 m5 sl b4id c : ℕ) : ℕ :=
  let n4s6:=k6N4 cb1 cb2
  let cb2r:=k6R2 cb2
  (List.range 6).countP fun f =>
    f != c &&
    (if Nat.blt f 5 then Nat.testBit m5 f else Nat.beq sl 1) &&
    let bsz:=if (Nat.beq b4id 1&&Nat.beq f cb1)||(Nat.beq b4id 2&&Nat.beq f cb2r) then 4 else 3
    k6CH szs6 ws6 n4s6 f c bsz
private def k6AB (szs6 ws6 : ℕ→ ℕ) (cb1 cb2 avfMode csAvf o10c : ℕ) (useO10 : Bool)
    (m5 sl b4id : ℕ) (isS : Bool) (c : ℕ) : ℕ :=
  let d3:=pop5 m5+sl
  let d4:=if Nat.beq b4id 0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let raw:=d2+k6Bn szs6 ws6 cb1 cb2 m5 sl b4id c - ws6 c
  let fl1 :=
    (Nat.beq avfMode 1&&!isS) ||
    (Nat.beq avfMode 2&&Nat.beq sl 0) ||
    (Nat.beq avfMode 3&&!Nat.testBit m5 csAvf&&c != csAvf) ||
    (useO10&&!Nat.testBit m5 o10c&&c != o10c)
  if fl1 then max raw 1 else raw
private lemma wsq_avail_k6 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑L3→ Fin 6) (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (ws6 : ℕ→ ℕ) (hws6 : ∀ i : Fin 6,(cS c3 (c6 i)).card=ws6 i.1)
    (v : Fin 13) (c : Fin 5) (hv_nc : v∉cS c3 (c6 ⟨c.1,by omega⟩))
    (Fcols : Finset (Fin 6))
    (hFcols_hit : ∀ f∈Fcols,∃ A : ↑L3,c3 A=c6 f∧v∈A.1∧
      (A.1∩cS c3 (c6 ⟨c.1,by omega⟩)).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fcols.card ≤
      ws6 c.1+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c6 ⟨c.1,by omega⟩))).card:=by
  let Sc:=cS c3 (c6 ⟨c.1,by omega⟩)
  let E2:=L.filter fun e=>e.card=2∧v∈e
  let Edisj:=L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc
  let Ehit:=E2.filter fun e=>(e∩Sc).Nonempty
  have hpart : E2.card=Edisj.card+Ehit.card:=by
    have hdisj : Disjoint Edisj Ehit:=disjoint_left.mpr fun e h1 h2=>by
      have hd:=(mem_filter.mp h1).2.2.2
      have hne:=(mem_filter.mp h2).2
      exact hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
    have hun : Edisj∪Ehit=E2:=by
      ext e;simp only [Edisj,Ehit,E2,mem_union,mem_filter]
      constructor
      · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
      · rintro ⟨hL,h2,hv⟩
        by_cases hd : Disjoint e Sc
        · left;exact ⟨hL,h2,hv,hd⟩
        · right;exact ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr (fun he=>hd (Finset.disjoint_iff_inter_eq_empty.mpr he))⟩
    rw [← hun,card_union_of_disjoint hdisj]
  let uE (e : B13) (he : e∈Ehit) : Fin 13:=((mem_filter.mp he).2).choose
  let uF (f : Fin 6) (hf : f∈Fcols) : Fin 13:=((hFcols_hit f hf).choose_spec.2.2).choose
  let SE : Finset (Fin 13):=Ehit.attach.image fun e=>uE e.1 e.2
  let SF : Finset (Fin 13):=Fcols.attach.image fun f=>uF f.1 f.2
  have hSE_sub : SE⊆Sc:=by
    intro u hu;obtain ⟨e,_,rfl⟩:=mem_image.mp hu
    exact (mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).2
  have hSF_sub : SF⊆Sc:=by
    intro u hu;obtain ⟨f,_,rfl⟩:=mem_image.mp hu
    exact (mem_inter.mp ((hFcols_hit f.1 f.2).choose_spec.2.2).choose_spec).2
  have hSE_card : SE.card=Ehit.card:=by
    rw [show Ehit.card=Ehit.attach.card from card_attach.symm]
    refine card_image_of_injective _ fun e1 e2 heq=>?_
    apply Subtype.ext
    have hu1:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).1
    have hu1S:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).2
    have hu2' : uE e2.1 e2.2∈e2.1:=(mem_inter.mp ((mem_filter.mp e2.2).2).choose_spec).1
    have hu2 : uE e1.1 e1.2∈e2.1:=heq.symm ▸ hu2'
    have hv1:=(mem_filter.mp (mem_filter.mp e1.2).1).2.2
    have hv2:=(mem_filter.mp (mem_filter.mp e2.2).1).2.2
    have hL1:=(mem_filter.mp (mem_filter.mp e1.2).1).1
    have hL2:=(mem_filter.mp (mem_filter.mp e2.2).1).1
    have hne_vu : v≠uE e1.1 e1.2:=fun h=>hv_nc (h ▸ hu1S)
    by_contra hne
    have h2 : ({v,uE e1.1 e1.2} : Finset (Fin 13))⊆e1.1∩e2.1:=by
      intro x hx;rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hv1,hv2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
    have hc:=(card_le_card h2).trans (hlin e1.1 hL1 e2.1 hL2 hne)
    rw [card_pair hne_vu] at hc;omega
  have hSF_card : SF.card=Fcols.card:=by
    rw [show Fcols.card=Fcols.attach.card from card_attach.symm]
    refine card_image_of_injective _ fun f1 f2 heq=>?_
    apply Subtype.ext
    let A1:=(hFcols_hit f1.1 f1.2).choose
    let A2:=(hFcols_hit f2.1 f2.2).choose
    have hA1:=(hFcols_hit f1.1 f1.2).choose_spec
    have hA2:=(hFcols_hit f2.1 f2.2).choose_spec
    have hu1:=(mem_inter.mp hA1.2.2.choose_spec).1
    have hu1S:=(mem_inter.mp hA1.2.2.choose_spec).2
    have hu2' : uF f2.1 f2.2∈A2.1:=(mem_inter.mp hA2.2.2.choose_spec).1
    have hu2 : uF f1.1 f1.2∈A2.1:=heq.symm ▸ hu2'
    have hne_vu : v≠uF f1.1 f1.2:=fun h=>hv_nc (h ▸ hu1S)
    have hA1L : A1.1∈L:=((mL3i hL3_def).mp A1.2).1
    have hA2L : A2.1∈L:=((mL3i hL3_def).mp A2.2).1
    have hAeq : A1.1=A2.1:=by
      by_contra hne
      have h2 : ({v,uF f1.1 f1.2} : Finset (Fin 13))⊆A1.1∩A2.1:=by
        intro x hx;rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hA1.2.1,hA2.2.1⟩
        · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
      have hc:=(card_le_card h2).trans (hlin A1.1 hA1L A2.1 hA2L hne)
      rw [card_pair hne_vu] at hc;omega
    have hce : c6 f1.1=c6 f2.1:=hA1.1.symm.trans ((congrArg c3 (Subtype.ext hAeq)).trans hA2.1)
    exact hc6_inj hce
  have hdisj_SF : Disjoint SE SF:=disjoint_left.mpr fun u huE huF=>by
    obtain ⟨e,_,rfl⟩:=mem_image.mp huE
    obtain ⟨f,_,heq⟩:=mem_image.mp huF
    let A:=(hFcols_hit f.1 f.2).choose
    have hA:=(hFcols_hit f.1 f.2).choose_spec
    have hAL:=((mL3i hL3_def).mp A.2).1
    have hA3:=((mL3i hL3_def).mp A.2).2
    have hEL:=(mem_filter.mp (mem_filter.mp e.2).1).1
    have hE2:=(mem_filter.mp (mem_filter.mp e.2).1).2.1
    have hEv:=(mem_filter.mp (mem_filter.mp e.2).1).2.2
    have hu1:=(mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).1
    have hu1S:=(mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).2
    have hu2' : uF f.1 f.2∈A.1:=(mem_inter.mp hA.2.2.choose_spec).1
    have hu2 : uE e.1 e.2∈A.1:=heq ▸ hu2'
    have hne_vu : v≠uE e.1 e.2:=fun h=>hv_nc (h ▸ hu1S)
    have hne_eA : e.1≠A.1:=fun h=>by rw [h] at hE2;omega
    have h2 : ({v,uE e.1 e.2} : Finset (Fin 13))⊆e.1∩A.1:=by
      intro x hx;rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hEv,hA.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
    have hc:=(card_le_card h2).trans (hlin e.1 hEL A.1 hAL hne_eA)
    rw [card_pair hne_vu] at hc;omega
  have hcard_le : Ehit.card+Fcols.card≤ ws6 c.1:=by
    rw [← hSE_card,← hSF_card,← card_union_of_disjoint hdisj_SF,← hws6 ⟨c.1,by omega⟩]
    exact card_le_card (union_subset hSE_sub hSF_sub)
  change E2.card+Fcols.card≤ ws6 c.1+Edisj.card;omega
private lemma avf_ge_one_of_disj_vertex (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (S : B13) (v w : Fin 13) (hvw : v≠w)
    (hv_nS : v∉S) (hw_nS : w∉S)
    (hno3 : ∀ b∈L3,¬ (v∈b∧w∈b)) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e S).card:=by
  obtain ⟨e,heL,hve,hwe⟩:=hcov v w hvw
  have he2 : e.card=2:=by
    have hge:=hsize e heL
    by_contra hne
    exact hno3 e ((mL3i hL3_def).mpr ⟨heL,by omega⟩) ⟨hve,hwe⟩
  have he_eq : e={v,w}:=by
    have hsub : ({v,w} : Finset (Fin 13))⊆e:=by
      intro x hx;rcases mem_insert.mp hx with rfl | hx'
      · exact hve
      · rw [mem_singleton.mp hx'];exact hwe
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvw,he2])).symm
  have hdisj : Disjoint e S:=disjoint_left.mpr fun x hxe hxS=>by
    rw [he_eq] at hxe;rcases mem_insert.mp hxe with rfl | hx'
    · exact hv_nS hxS
    · rw [mem_singleton.mp hx'] at hxS;exact hw_nS hxS
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨heL,he2,hve,hdisj⟩⟩
private lemma avf_ge_one_of_d3_zero (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (c3 : ↑L3→ Fin 6) (c : Fin 6) (w v : Fin 13)
    (hw0 : (L3.filter fun b=>w∈b).card=0)
    (hvw : v≠w) (hv_nc : v∉cS c3 c) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 c)).card:=by
  have hw_nL3 : ∀ b∈L3,w∉b:=fun b hb hwb=>by
    have : 0 < (L3.filter fun b=>w∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hwb⟩⟩
    omega
  have hw_nc : w∉cS c3 c:=fun h=>by
    obtain ⟨B,_,hwB⟩:=mcS.mp h;exact hw_nL3 B.1 B.2 hwB
  exact avf_ge_one_of_disj_vertex L hL3_def hsize hcov (cS c3 c) v w hvw hv_nc hw_nc
    fun b hb h=>hw_nL3 b hb h.2
private lemma avf_ge_one_of_d3_one (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (c3 : ↑L3→ Fin 6) (c0 c : Fin 6) (hcc0 : c≠c0) (w v : Fin 13)
    (hw1 : (L3.filter fun b=>w∈b).card=1)
    (hw_c0 : w∈cS c3 c0) (hv_nc0 : v∉cS c3 c0) (hv_nc : v∉cS c3 c) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 c)).card:=by
  obtain ⟨B0,hB0c,hwB0⟩:=mcS.mp hw_c0
  have honly : ∀ b∈L3,w∈b→ b=B0.1:=fun b hb hwb=>by
    have hsub : ({B0.1} : Finset B13)⊆L3.filter (fun b=>w∈b):=by
      intro x hx;rw [mem_singleton.mp hx];exact mem_filter.mpr ⟨B0.2,hwB0⟩
    have heq:=eq_of_subset_of_card_le hsub (by rw [card_singleton];exact hw1.le)
    exact mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hb,hwb⟩)
  have hvw : v≠w:=fun h=>hv_nc0 (h ▸ hw_c0)
  have hw_nc : w∉cS c3 c:=fun h=>by
    obtain ⟨B,hBc,hwB⟩:=mcS.mp h
    have hBeq : B=B0:=Subtype.ext (honly B.1 B.2 hwB)
    exact hcc0 (hBc.symm.trans ((congrArg c3 hBeq).trans hB0c))
  have hno3 : ∀ b∈L3,¬ (v∈b∧w∈b):=fun b hb ⟨hvb,hwb⟩ =>
    hv_nc0 (mcS.mpr ⟨B0,hB0c,honly b hb hwb ▸ hvb⟩)
  exact avf_ge_one_of_disj_vertex L hL3_def hsize hcov (cS c3 c) v w hvw hv_nc hw_nc hno3
private def k6Dflt : K6TRow :=
  ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
private def checkK6SigTableFast (rows : List K6TRow) (cb1 cb2 avfMode csAvf o10c : ℕ) (useO10 : Bool)
    (szs6 ws6 : ℕ→ ℕ) (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ) : Bool :=
  let nTF:=rows.length
  let splitB4Real:=Nat.beq cb2 99||!Nat.beq cb1 cb2
  (List.range 32).all fun m5 =>
  (List.range 2).all fun sl =>
  (List.range 3).all fun b4id =>
  [false,true].all fun isS =>
    if validSig m5 sl b4id isS then
      let i:=tyOf m5 sl b4id isS
      let t:=rows.getD i k6Dflt
      let d3:=pop5 m5+sl
      let d4:=if Nat.beq b4id 0 then 0 else 1
      let d2:=12 - 2*d3 - d4
      let rem:=if isS then (if Nat.beq sl 1 then 7 else 8) else (if Nat.beq sl 1 then 6 else 7)
      Nat.blt i nTF &&
      Nat.beq t.d3 d3 &&
      Nat.beq t.d4 d4 &&
      Nat.beq t.sl sl &&
      (t.isS==isS) &&
      (if splitB4Real then Nat.beq t.b4 b4id else true) &&
      Nat.ble (d2 - t.nd) rem &&
      (List.range 5).all fun c =>
        (t.inC c==Nat.testBit m5 c) &&
        (if t.cAllow c then
          (!Nat.testBit m5 c) &&
          Nat.ble (t.cAvf c) (k6AB szs6 ws6 cb1 cb2 avfMode csAvf o10c useO10 m5 sl b4id isS c)
        else true)
    else true
private def k6Rank (m5 sl b4id : ℕ) : ℕ :=
  let d3:=pop5 m5+sl
  let d4:=if Nat.beq b4id 0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let in0:=Nat.testBit m5 0
  if Nat.beq d2 12 then 0
  else if Nat.beq d2 10&&Nat.beq sl 1 then 1
  else if Nat.beq d2 10&&!in0 then 2
  else if Nat.beq d2 10 then 3
  else if Nat.beq d2 9&&Nat.beq sl 1 then 4
  else if Nat.beq d2 9&&!in0 then 5
  else if Nat.beq d2 9 then 6
  else if Nat.beq d2 8&&Nat.beq sl 1&&!in0 then 7
  else if Nat.beq d2 8&&Nat.beq sl 1 then 8
  else 9
private lemma k6Rank_le_9 (m5 sl b4id : ℕ) : k6Rank m5 sl b4id≤ 9:=by
  unfold k6Rank;dsimp only
  split_ifs <;> omega
private lemma k6Rank_eq_0 (m5 sl b4id : ℕ) (h : k6Rank m5 sl b4id=0) :
    12 - 2*(pop5 m5+sl) - (if Nat.beq b4id 0 then 0 else 1)=12:=by
  unfold k6Rank at h;dsimp only at h
  by_cases h0 : Nat.beq (12 - 2*(pop5 m5+sl) - if Nat.beq b4id 0 then 0 else 1) 12=true
  · exact Nat.beq_eq.mp h0
  · rw [if_neg h0] at h;split_ifs at h <;> omega
private lemma k6Rank_eq_1 (m5 sl b4id : ℕ) (h : k6Rank m5 sl b4id=1) :
    12 - 2*(pop5 m5+sl) - (if Nat.beq b4id 0 then 0 else 1)=10∧sl=1:=by
  unfold k6Rank at h;dsimp only at h
  set d2:=12 - 2*(pop5 m5+sl) - (if Nat.beq b4id 0 then 0 else 1)
  by_cases h0 : Nat.beq d2 12=true
  · rw [if_pos h0] at h;omega
  rw [if_neg h0] at h
  by_cases h1 : (Nat.beq d2 10&&Nat.beq sl 1)=true
  · simp only [Bool.and_eq_true,Nat.beq_eq] at h1;exact h1
  rw [if_neg h1] at h
  by_cases h2 : (Nat.beq d2 10&&!Nat.testBit m5 0)=true;· rw [if_pos h2] at h;omega
  rw [if_neg h2] at h
  by_cases h3 : Nat.beq d2 10=true;· rw [if_pos h3] at h;omega
  rw [if_neg h3] at h
  by_cases h4 : (Nat.beq d2 9&&Nat.beq sl 1)=true;· rw [if_pos h4] at h;omega
  rw [if_neg h4] at h
  by_cases h5 : (Nat.beq d2 9&&!Nat.testBit m5 0)=true;· rw [if_pos h5] at h;omega
  rw [if_neg h5] at h
  by_cases h6 : Nat.beq d2 9=true;· rw [if_pos h6] at h;omega
  rw [if_neg h6] at h
  by_cases h7 : (Nat.beq d2 8&&Nat.beq sl 1&&!Nat.testBit m5 0)=true;· rw [if_pos h7] at h;omega
  rw [if_neg h7] at h
  by_cases h8 : (Nat.beq d2 8&&Nat.beq sl 1)=true;· rw [if_pos h8] at h;omega
  rw [if_neg h8] at h;omega
private lemma k6Rank_in0_false (m5 sl b4id : ℕ) (h : k6Rank m5 sl b4id=0∨k6Rank m5 sl b4id=1∨
    k6Rank m5 sl b4id=2∨k6Rank m5 sl b4id=4∨k6Rank m5 sl b4id=5∨k6Rank m5 sl b4id=7) :
    Nat.testBit m5 0=false:=by
  have hpop0 : ∀ m,pop5 m=0→ Nat.testBit m 0=false:=fun m hp=>by
    unfold pop5 at hp
    cases h0 : Nat.testBit m 0;rfl;rw [h0] at hp;simp at hp
  unfold k6Rank at h;dsimp only at h
  set d4:=if Nat.beq b4id 0 then 0 else 1
  have hd4 : d4≤ 1:=by dsimp [d4];split_ifs <;> omega
  set d2:=12 - 2*(pop5 m5+sl) - d4
  by_cases h0 : Nat.beq d2 12=true
  · have hd : d2=12:=Nat.beq_eq.mp h0;exact hpop0 m5 (by omega)
  rw [if_neg h0] at h
  by_cases h1 : (Nat.beq d2 10&&Nat.beq sl 1)=true
  · simp only [Bool.and_eq_true,Nat.beq_eq] at h1;exact hpop0 m5 (by omega)
  rw [if_neg h1] at h
  by_cases h2 : (Nat.beq d2 10&&!Nat.testBit m5 0)=true
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h2;exact h2.2
  rw [if_neg h2] at h
  by_cases h3 : Nat.beq d2 10=true;· rw [if_pos h3] at h;omega
  rw [if_neg h3] at h
  by_cases h4 : (Nat.beq d2 9&&Nat.beq sl 1)=true
  · simp only [Bool.and_eq_true,Nat.beq_eq] at h4;exact hpop0 m5 (by omega)
  rw [if_neg h4] at h
  by_cases h5 : (Nat.beq d2 9&&!Nat.testBit m5 0)=true
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h5;exact h5.2
  rw [if_neg h5] at h
  by_cases h6 : Nat.beq d2 9=true;· rw [if_pos h6] at h;omega
  rw [if_neg h6] at h
  by_cases h7 : (Nat.beq d2 8&&Nat.beq sl 1&&!Nat.testBit m5 0)=true
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h7;exact h7.2
  rw [if_neg h7] at h
  by_cases h8 : (Nat.beq d2 8&&Nat.beq sl 1)=true;· rw [if_pos h8] at h;omega
  rw [if_neg h8] at h;omega
private def k6ValidBase (cb1 cb2 : ℕ) (szs6 ws6 : ℕ→ ℕ) (m5 sl b4id : ℕ) : Bool :=
  let d3:=pop5 m5+sl
  let d4:=if Nat.beq b4id 0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let wlIs4:=Nat.beq cb2 99
  let non4 (c : ℕ) : Bool:=Nat.blt (k6N4 cb1 cb2 c) (szs6 c)
  Nat.blt sl 2 &&
  Nat.blt b4id 3 &&
  Nat.blt (if Nat.beq sl 1 then 6 else 7) d2 &&
  (if Nat.beq (ws6 0) 13 then Nat.testBit m5 0 else true) &&
  if Nat.beq b4id 0 then
    (if Nat.beq sl 1 then non4 5 else true) &&
    (List.range 5).all fun c=>!Nat.testBit m5 c||non4 c
  else if Nat.beq b4id 1 then
    Nat.testBit m5 cb1 &&
    (if Nat.beq sl 1 then non4 5 else true) &&
    (List.range 5).all fun c=>Nat.beq c cb1||!Nat.testBit m5 c||non4 c
  else
    if wlIs4 then
      Nat.beq sl 1 &&
      (List.range 5).all fun c=>!Nat.testBit m5 c||non4 c
    else
      Nat.testBit m5 cb2 &&
      (if Nat.beq sl 1 then non4 5 else true) &&
      (List.range 5).all fun c=>Nat.beq c cb2||!Nat.testBit m5 c||non4 c
private def k6ValidSigStd (cb1 cb2 mode : ℕ) (szs6 ws6 : ℕ→ ℕ) (m5 sl b4id : ℕ) (isS : Bool) : Bool :=
  let rk:=k6Rank m5 sl b4id
  let vsIn0False:=Nat.beq mode 0||Nat.beq mode 1||Nat.beq mode 2 ||
                    Nat.beq mode 4||Nat.beq mode 5||Nat.beq mode 7
  k6ValidBase cb1 cb2 szs6 ws6 m5 sl b4id &&
  if Nat.blt mode 9 then
    if isS then Nat.beq rk mode
    else
      (if Nat.beq mode 0 then Nat.blt 0 rk else Nat.ble mode rk) &&
      (if Nat.beq (ws6 0) 12&&vsIn0False then Nat.testBit m5 0 else true)
  else
    !isS&&Nat.beq rk 9
private lemma k6_non4_of_mem_colorSupp {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hne12 : b₁≠b₂) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (cb1 cb2 : ℕ) (szs6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hcb1_lt5 : cb1 < 5) (hcb2_valid : cb2=99∨cb2 < 5)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩)
    (v : Fin 13) (c : Fin 6) (hvS : v∈cS c3 (c6 c))
    (hnot1 : c.1=cb1→ v∉b₁) (hnot2 : c.1=k6R2 cb2→ v∉b₂) :
    k6N4 cb1 cb2 c.1 < szs6 c.1:=by
  obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
  obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
  have hBne1 : B≠⟨b₁,h1⟩:=fun heq=>by
    have hce : c.1=cb1:=congrArg Fin.val (hc6_inj (hBc.symm.trans ((congrArg c3 heq).trans hc1)))
    have hBv : B.1=b₁:=congrArg Subtype.val heq
    exact hnot1 hce (hBv ▸ hvB)
  have hBne2 : B≠⟨b₂,h2⟩:=fun heq=>by
    have hce : c.1=k6R2 cb2:=congrArg Fin.val (hc6_inj (hBc.symm.trans ((congrArg c3 heq).trans hc2)))
    have hBv : B.1=b₂:=congrArg Subtype.val heq
    exact hnot2 hce (hBv ▸ hvB)
  let cls:=Finset.univ.filter fun X : ↑L3=>c3 X=c6 c
  have hBm : B∈cls:=mem_filter.mpr ⟨mem_univ _,hBc⟩
  have hcls_card : cls.card=szs6 c.1:=hsz6 c
  unfold k6N4
  by_cases e1 : c.1=cb1 <;> by_cases e2 : c.1=k6R2 cb2
  · have h1m : (⟨b₁,h1⟩ : ↑L3)∈cls:=mem_filter.mpr ⟨mem_univ _,hc1.trans (congrArg c6 (Fin.ext e1.symm))⟩
    have h2m : (⟨b₂,h2⟩ : ↑L3)∈cls:=mem_filter.mpr ⟨mem_univ _,hc2.trans (congrArg c6 (Fin.ext e2.symm))⟩
    have h12 : (⟨b₁,h1⟩ : ↑L3)≠⟨b₂,h2⟩:=fun h=>hne12 (congrArg Subtype.val h)
    have hsub : ({B,⟨b₁,h1⟩,⟨b₂,h2⟩} : Finset (↑L3))⊆cls:=by
      intro X hX;rcases mem_insert.mp hX with rfl | hX'
      · exact hBm
      · rcases mem_insert.mp hX' with rfl | hX'';exact h1m;rw [mem_singleton.mp hX''];exact h2m
    have hc3' : 3≤ cls.card:=by
      calc 3=({B,⟨b₁,h1⟩,⟨b₂,h2⟩} : Finset (↑L3)).card:=by
            rw [card_insert_of_notMem (by simp [hBne1,hBne2]),card_pair h12]
        _≤ cls.card:=card_le_card hsub
    simp only [Nat.beq_eq];split_ifs <;> omega
  · have h1m : (⟨b₁,h1⟩ : ↑L3)∈cls:=mem_filter.mpr ⟨mem_univ _,hc1.trans (congrArg c6 (Fin.ext e1.symm))⟩
    have hsub : ({B,⟨b₁,h1⟩} : Finset (↑L3))⊆cls:=by
      intro X hX;rcases mem_insert.mp hX with rfl | hX';exact hBm;rw [mem_singleton.mp hX'];exact h1m
    have hc2' : 2≤ cls.card:=by
      calc 2=({B,⟨b₁,h1⟩} : Finset (↑L3)).card:=(card_pair hBne1).symm
        _≤ cls.card:=card_le_card hsub
    simp only [Nat.beq_eq];split_ifs <;> omega
  · have h2m : (⟨b₂,h2⟩ : ↑L3)∈cls:=mem_filter.mpr ⟨mem_univ _,hc2.trans (congrArg c6 (Fin.ext e2.symm))⟩
    have hsub : ({B,⟨b₂,h2⟩} : Finset (↑L3))⊆cls:=by
      intro X hX;rcases mem_insert.mp hX with rfl | hX';exact hBm;rw [mem_singleton.mp hX'];exact h2m
    have hc2' : 2≤ cls.card:=by
      calc 2=({B,⟨b₂,h2⟩} : Finset (↑L3)).card:=(card_pair hBne2).symm
        _≤ cls.card:=card_le_card hsub
    simp only [Nat.beq_eq];split_ifs <;> omega
  · have hc1' : 1≤ cls.card:=card_pos.mpr ⟨B,hBm⟩
    simp only [Nat.beq_eq];split_ifs <;> omega
set_option maxHeartbeats 800000 in
private lemma k6_surj_vact_base (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (cb1 cb2 : ℕ) (szs6 ws6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hcb1_lt5 : cb1 < 5) (hcb2_valid : cb2=99∨cb2 < 5)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩) :
    let Vact : B13:=Finset.univ.filter fun v : Fin 13 =>
      (if v∈cS c3 (c6 5) then 6 else 7) < (L.filter fun e=>e.card=2∧v∈e).card
    Disjoint Vact (b₁∩b₂)∧
    (∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 6 else 7)∧
    (∀ v∈Vact,
      let m5:=mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)
      let sl:=if v∈cS c3 (c6 5) then 1 else 0
      let b4id:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
      (L3.filter fun b=>v∈b).card=pop5 m5+sl∧
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(if Nat.beq b4id 0 then 0 else 1)∧
      (L.filter fun e=>e.card=2∧v∈e).card=12 - 2*(pop5 m5+sl) - (if Nat.beq b4id 0 then 0 else 1)∧
      k6ValidBase cb1 cb2 szs6 ws6 m5 sl b4id=true):=by
  intro Vact
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hVact_disj : Disjoint Vact (b₁∩b₂):=disjoint_left.mpr fun v hvV hv12=>by
    have hvlt:=(mem_filter.mp hvV).2
    have h1 : v∈b₁:=(mem_inter.mp hv12).1
    have h2 : v∈b₂:=(mem_inter.mp hv12).2
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    have hd4_2 : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2:=by
      rw [hL4_eq,filter_insert,if_pos h1,filter_singleton,if_pos h2,card_pair hne12]
    have hd3_ge2 : 2≤ (L3.filter fun b=>v∈b).card:=by
      have hsub : ({b₁,b₂} : Finset B13)⊆L3.filter fun b=>v∈b:=by
        intro b hb;rcases mem_insert.mp hb with rfl | hb'
        · exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₁L,by omega⟩,h1⟩
        · rw [mem_singleton.mp hb'];exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₂L,by omega⟩,h2⟩
      calc 2=({b₁,b₂} : Finset B13).card:=(card_pair hne12).symm
        _≤ _:=card_le_card hsub
    rw [← hL3_def] at hdeg;split_ifs at hvlt <;> omega
  have hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 6 else 7:=fun v hv=>by
    simp only [Vact,mem_filter,mem_univ,true_and,not_lt] at hv;exact hv
  refine ⟨hVact_disj,hnd_out,fun v hv=>?_⟩
  have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
  have hd3_eq : (L3.filter fun b=>v∈b).card =
      pop5 (mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)) +
        (if v∈cS c3 (c6 5) then 1 else 0):=by
    rw [d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v,pop5_mask5Of]
  have hd4_eq : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
      if Nat.beq (if v∈b₁ then 1 else if v∈b₂ then 2 else 0) 0 then 0 else 1:=by
    rw [hL4_eq]
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · exact absurd ⟨h1,h2⟩ hnot12
    · simp [filter_insert,filter_singleton,h1,h2]
    · simp [filter_insert,filter_singleton,h1,h2]
    · simp [filter_insert,filter_singleton,h1,h2]
  have hd2_eq : (L.filter fun e=>e.card=2∧v∈e).card =
      12 - 2*(pop5 (mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)) +
        (if v∈cS c3 (c6 5) then 1 else 0)) -
        (if Nat.beq (if v∈b₁ then 1 else if v∈b₂ then 2 else 0) 0 then 0 else 1):=by
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_eq,hd4_eq] at hdeg;omega
  refine ⟨hd3_eq,hd4_eq,hd2_eq,?_⟩
  set m5:=mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)
  set sl:=if v∈cS c3 (c6 5) then 1 else 0
  set b4id:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  have hvlt : (if Nat.beq sl 1 then 6 else 7) < 12 - 2*(pop5 m5+sl) - (if Nat.beq b4id 0 then 0 else 1):=by
    have h:=(mem_filter.mp hv).2
    rw [hd2_eq] at h
    by_cases hs : v∈cS c3 (c6 5)
    · have hsl : sl=1:=if_pos hs
      rw [if_pos hs] at h;rw [hsl] at h ⊢;exact h
    · have hsl : sl=0:=if_neg hs
      rw [if_neg hs] at h;rw [hsl] at h ⊢;exact h
  have hws0_13 : Nat.beq (ws6 0) 13=true→ Nat.testBit m5 0=true:=fun h13=>by
    have hcard13 : (cS c3 (c6 0)).card=13 :=
      (cScW6 c3 hc3 (c6 0)).trans ((hws6 0).trans (Nat.beq_eq.mp h13))
    have huniv : cS c3 (c6 0)=Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,hcard13])
    exact (testBit_mask5Of (fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)) 0).mpr (huniv ▸ mem_univ v)
  have hnon4:=k6_non4_of_mem_colorSupp hL3_def b₁ b₂ hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj cb1 cb2 szs6 hsz6 hcb1_lt5 hcb2_valid hb₁c hb₂c v
  unfold k6ValidBase;dsimp only
  simp only [Bool.and_eq_true,Nat.blt_eq]
  refine ⟨⟨⟨⟨by dsimp [sl];split_ifs <;> omega,by dsimp [b4id];split_ifs <;> omega⟩,hvlt⟩,?_⟩,?_⟩
  · by_cases h13 : Nat.beq (ws6 0) 13=true
    · rw [if_pos h13];exact hws0_13 h13
    · rw [if_neg h13]
  · by_cases h1 : v∈b₁
    · have hb41 : b4id=1:=if_pos h1
      have hnb2 : v∉b₂:=fun h2=>hnot12 ⟨h1,h2⟩
      rw [hb41,if_neg (by decide),if_pos (by decide)]
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq,Nat.beq_eq]
      obtain ⟨h1L3,hc1⟩:=hb₁c
      refine ⟨⟨(testBit_mask5Of _ ⟨cb1,hcb1_lt5⟩).mpr (mcS.mpr ⟨⟨b₁,h1L3⟩,hc1,h1⟩),?_⟩,?_⟩
      · by_cases hs : v∈cS c3 (c6 5)
        · have hsl : sl=1:=if_pos hs
          rw [hsl,if_pos (by decide)]
          exact Nat.blt_eq.mpr (hnon4 5 hs (fun he=>by omega) (fun _=>hnb2))
        · have hsl : sl=0:=if_neg hs;rw [hsl,if_neg (by decide)]
      · intro c hc
        by_cases hcc : c=cb1
        · left;left;exact hcc
        · by_cases htb : Nat.testBit m5 c=true
          · right
            have hvS : v∈cS c3 (c6 ⟨c,by omega⟩):=(testBit_mask5Of _ ⟨c,hc⟩).mp htb
            exact hnon4 ⟨c,by omega⟩ hvS (fun he=>absurd he hcc) (fun _=>hnb2)
          · left;right;cases h' : Nat.testBit m5 c;rfl;exact absurd h' htb
    · by_cases h2 : v∈b₂
      · have hb42 : b4id=2:=by dsimp [b4id];rw [if_neg h1,if_pos h2]
        rw [hb42,if_neg (by decide),if_neg (by decide)]
        obtain ⟨h2L3,hc2⟩:=hb₂c
        rcases hcb2_valid with rfl | hcb2_lt5
        · rw [if_pos (by decide)]
          have hvS5 : v∈cS c3 (c6 5):=mcS.mpr ⟨⟨b₂,h2L3⟩,hc2,h2⟩
          have hsl : sl=1:=if_pos hvS5
          simp only [Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq]
          refine ⟨hsl,fun c hc=>?_⟩
          by_cases htb : Nat.testBit m5 c=true
          · right
            have hvS : v∈cS c3 (c6 ⟨c,by omega⟩):=(testBit_mask5Of _ ⟨c,hc⟩).mp htb
            exact hnon4 ⟨c,by omega⟩ hvS (fun _=>h1) (fun he=>by unfold k6R2 at he;simp at he;omega)
          · left;cases h' : Nat.testBit m5 c;rfl;exact absurd h' htb
        · have hne99 : ¬ (Nat.beq cb2 99=true):=fun h=>by have:=Nat.beq_eq.mp h;omega
          have hreal : k6R2 cb2=cb2:=by unfold k6R2;rw [if_neg hne99]
          rw [if_neg hne99]
          simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq,Nat.beq_eq]
          refine ⟨⟨(testBit_mask5Of _ ⟨cb2,hcb2_lt5⟩).mpr (mcS.mpr ⟨⟨b₂,h2L3⟩,hc2.trans (congrArg c6 (Fin.ext hreal)),h2⟩),?_⟩,?_⟩
          · by_cases hs : v∈cS c3 (c6 5)
            · have hsl : sl=1:=if_pos hs
              rw [hsl,if_pos (by decide)]
              exact Nat.blt_eq.mpr (hnon4 5 hs (fun he=>by omega) (fun he=>by rw [hreal] at he;omega))
            · have hsl : sl=0:=if_neg hs;rw [hsl,if_neg (by decide)]
          · intro c hc
            by_cases hcc : c=cb2
            · left;left;exact hcc
            · by_cases htb : Nat.testBit m5 c=true
              · right
                have hvS : v∈cS c3 (c6 ⟨c,by omega⟩):=(testBit_mask5Of _ ⟨c,hc⟩).mp htb
                exact hnon4 ⟨c,by omega⟩ hvS (fun _=>h1) (fun he=>absurd (hreal ▸ he) hcc)
              · left;right;cases h' : Nat.testBit m5 c;rfl;exact absurd h' htb
      · have hb40 : b4id=0:=by dsimp [b4id];rw [if_neg h1,if_neg h2]
        rw [hb40,if_pos (by decide)]
        simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq]
        refine ⟨?_,?_⟩
        · by_cases hs : v∈cS c3 (c6 5)
          · have hsl : sl=1:=if_pos hs
            rw [hsl,if_pos (by decide)]
            exact Nat.blt_eq.mpr (hnon4 5 hs (fun _=>h1) (fun _=>h2))
          · have hsl : sl=0:=if_neg hs;rw [hsl,if_neg (by decide)]
        · intro c hc
          by_cases htb : Nat.testBit m5 c=true
          · right
            have hvS : v∈cS c3 (c6 ⟨c,by omega⟩):=(testBit_mask5Of _ ⟨c,hc⟩).mp htb
            exact hnon4 ⟨c,by omega⟩ hvS (fun _=>h1) (fun _=>h2)
          · left;cases h' : Nat.testBit m5 c;rfl;exact absurd h' htb
set_option maxHeartbeats 800000 in
private theorem k6_surj_std_cascade (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hW12 : 12≤ (L3.biUnion id).card)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (cb1 cb2 : ℕ) (szs6 ws6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hcb1_lt5 : cb1 < 5) (hcb2_valid : cb2=99∨cb2 < 5)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩)
    (hclose : ∀ (m : ℕ),m≤ 9 →
      ∀ (vstar : Option (Fin 13)) (Vact : B13),
        Disjoint Vact (b₁∩b₂) →
        (∀ v : Fin 13,v∉Vact →
          (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 6 else 7) →
        (∀ v∈Vact,
          k6ValidSigStd cb1 cb2 m szs6 ws6
            (mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩))
            (if v∈cS c3 (c6 5) then 1 else 0)
            (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)
            (decide (vstar=some v))=true) →
        (decide (m < 9)=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1) →
        (m=0→ ∃ w : Fin 13,(L3.filter fun b=>w∈b).card=0∧vstar=some w) →
        (m=1→ ∃ w : Fin 13,(L3.filter fun b=>w∈b).card=1∧w∈cS c3 (c6 5)) →
        (∀ v∈Vact,
          let m5:=mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)
          let sl:=if v∈cS c3 (c6 5) then 1 else 0
          let b4id:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
          (L3.filter fun b=>v∈b).card=pop5 m5+sl∧
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(if Nat.beq b4id 0 then 0 else 1)) →
        False) :
    False:=by
  let Vact : B13:=Finset.univ.filter fun v : Fin 13 =>
    (if v∈cS c3 (c6 5) then 6 else 7) < (L.filter fun e=>e.card=2∧v∈e).card
  let m5 (v : Fin 13) : ℕ:=mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c6 5) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  let rk (v : Fin 13) : ℕ:=k6Rank (m5 v) (sl v) (b4id v)
  obtain ⟨hVact_disj,hnd_out,hbase_v⟩ :=
    k6_surj_vact_base L hL3_def hsize hlin hcov b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
      c3 hc3 c6 hc6_inj cb1 cb2 szs6 ws6 hsz6 hws6 hcb1_lt5 hcb2_valid hb₁c hb₂c
  have huniq0 : ∀ u v : Fin 13,u∈Vact→ v∈Vact→ rk u=0→ rk v=0→ u=v:=by
    intro u v hu hv hru hrv;by_contra hne
    have hd3_0 : ∀ x∈Vact,rk x=0→ (L3.filter fun b=>x∈b).card=0:=fun x hx hrx=>by
      have h12:=k6Rank_eq_0 (m5 x) (sl x) (b4id x) hrx
      have hle1 : (if Nat.beq (b4id x) 0 then 0 else 1)≤ 1:=by split_ifs <;> omega
      have hb:=(hbase_v x hx).1;dsimp only [m5,sl] at h12;rw [hb];omega
    have hu_notW : u∉L3.biUnion id:=fun h=>by
      obtain ⟨b,hb,hub⟩:=mem_biUnion.mp h
      have : 1≤ (L3.filter fun b=>u∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hub⟩⟩
      have:=hd3_0 u hu hru;omega
    have hv_notW : v∉L3.biUnion id:=fun h=>by
      obtain ⟨b,hb,hvb⟩:=mem_biUnion.mp h
      have : 1≤ (L3.filter fun b=>v∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hvb⟩⟩
      have:=hd3_0 v hv hrv;omega
    have hsub : L3.biUnion id⊆Finset.univ \ {u,v}:=fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _,fun hmem=>by rcases mem_insert.mp hmem with rfl | h';exact hu_notW hx;exact hv_notW (mem_singleton.mp h' ▸ hx)⟩
    have hc:=card_le_card hsub
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,card_pair hne] at hc;omega
  have hws12_other : ∀ u v : Fin 13,ws6 0=12→ u≠v→ Nat.testBit (m5 u) 0=false→ Nat.testBit (m5 v) 0=true:=by
    intro u v hw12 huv huf
    have hu_not0 : u∉cS c3 (c6 0):=fun h=>by
      have ht : Nat.testBit (m5 u) (0 : Fin 5).1=true :=
        (testBit_mask5Of (fun c : Fin 5=>u∈cS c3 (c6 ⟨c.1,by omega⟩)) 0).mpr h
      change Nat.testBit (m5 u) (0 : Fin 5).1=false at huf
      rw [ht] at huf;exact absurd huf (by decide)
    have hcard12 : (cS c3 (c6 0)).card=12 :=
      (cScW6 c3 hc3 (c6 0)).trans ((hws6 0).trans hw12)
    have heq : cS c3 (c6 0)=Finset.univ.erase u :=
      eq_of_subset_of_card_le (fun x hx=>mem_erase.mpr ⟨fun h=>hu_not0 (h ▸ hx),mem_univ x⟩)
        (by rw [card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin,hcard12])
    have hv0 : v∈cS c3 (c6 0):=heq ▸ mem_erase.mpr ⟨huv.symm,mem_univ v⟩
    exact (testBit_mask5Of (fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)) 0).mpr hv0
  by_cases hlt9 : ∃ v∈Vact,rk v < 9
  · let rks:=Vact.image rk
    have hrks_ne : rks.Nonempty:=by obtain ⟨v,hv,_⟩:=hlt9;exact ⟨rk v,mem_image_of_mem rk hv⟩
    let m:=rks.min' hrks_ne
    obtain ⟨v0,hv0V,hrv0⟩:=mem_image.mp (min'_mem rks hrks_ne)
    have hm_le : ∀ v∈Vact,m≤ rk v:=fun v hv=>min'_le rks (rk v) (mem_image_of_mem rk hv)
    have hm_lt9 : m < 9:=by obtain ⟨v,hv,hlt⟩:=hlt9;exact lt_of_le_of_lt (hm_le v hv) hlt
    refine hclose m (by omega) (some v0) Vact hVact_disj hnd_out ?_ ?_ ?_ ?_ (fun v hv=>⟨(hbase_v v hv).1,(hbase_v v hv).2.1⟩)
    · intro v hv
      unfold k6ValidSigStd;dsimp only
      rw [Bool.and_eq_true]
      refine ⟨(hbase_v v hv).2.2.2,?_⟩
      rw [if_pos (Nat.blt_eq.mpr hm_lt9)]
      by_cases hveq : v0=v
      · subst hveq;simp only [decide_true,↓reduceIte,Nat.beq_eq];exact hrv0
      · have hne : some v0≠some v:=fun h=>hveq (Option.some.inj h)
        rw [if_neg (by simp [hne]),Bool.and_eq_true]
        refine ⟨?_,?_⟩
        · by_cases hm0 : m=0
          · rw [if_pos (Nat.beq_eq.mpr hm0),Nat.blt_eq]
            by_contra h0;push Not at h0
            exact hveq (huniq0 v0 v hv0V hv (hrv0.trans hm0) (Nat.le_zero.mp h0))
          · rw [if_neg (fun h=>hm0 (Nat.beq_eq.mp h)),Nat.ble_eq];exact hm_le v hv
        · by_cases h12f : (Nat.beq (ws6 0) 12&&(Nat.beq m 0||Nat.beq m 1||Nat.beq m 2||Nat.beq m 4||Nat.beq m 5||Nat.beq m 7))=true
          · rw [if_pos h12f]
            simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h12f
            have hrf : rk v0=0∨rk v0=1∨rk v0=2∨rk v0=4∨rk v0=5∨rk v0=7:=by
              rcases h12f.2 with (((((h|h)|h)|h)|h)|h) <;> omega
            exact hws12_other v0 v h12f.1 hveq (k6Rank_in0_false (m5 v0) (sl v0) (b4id v0) hrf)
          · rw [if_neg h12f]
    · intro _
      have heq : Vact.filter (fun v=>decide (some v0=some v)=true)={v0}:=by
        ext v;simp only [mem_filter,decide_eq_true_eq,Option.some.injEq,mem_singleton]
        exact ⟨fun h=>h.2.symm,fun h=>by subst h;exact ⟨hv0V,rfl⟩⟩
      rw [heq,card_singleton]
    · intro hm0
      have h12:=k6Rank_eq_0 (m5 v0) (sl v0) (b4id v0) (hrv0.trans hm0)
      have hle1 : (if Nat.beq (b4id v0) 0 then 0 else 1)≤ 1:=by split_ifs <;> omega
      have hb:=(hbase_v v0 hv0V).1;dsimp only [m5,sl] at h12
      exact ⟨v0,by rw [hb];omega,rfl⟩
    · intro hm1
      have h10:=k6Rank_eq_1 (m5 v0) (sl v0) (b4id v0) (hrv0.trans hm1)
      have hle1 : (if Nat.beq (b4id v0) 0 then 0 else 1)≤ 1:=by split_ifs <;> omega
      have hb:=(hbase_v v0 hv0V).1;dsimp only [m5,sl] at h10
      have hv0S : v0∈cS c3 (c6 5):=by
        by_contra hn;have h0:=h10.2;rw [if_neg hn] at h0;omega
      exact ⟨v0,by rw [hb];omega,hv0S⟩
  · push Not at hlt9
    refine hclose 9 (le_refl 9) none Vact hVact_disj hnd_out ?_ (by intro h;exact absurd h (by decide))
      (by intro h;omega) (by intro h;omega) (fun v hv=>⟨(hbase_v v hv).1,(hbase_v v hv).2.1⟩)
    intro v hv
    have hrk9 : rk v=9:=by have h1:=hlt9 v hv;have h2 : rk v≤ 9:=k6Rank_le_9 (m5 v) (sl v) (b4id v);omega
    unfold k6ValidSigStd;dsimp only
    rw [Bool.and_eq_true];refine ⟨(hbase_v v hv).2.2.2,?_⟩
    rw [if_neg (by decide)]
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,reduceCtorEq,not_false_eq_true,Nat.beq_eq,true_and]
    exact hrk9
set_option maxHeartbeats 1000000 in
private theorem close_k6_surj_mode_noforce (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter (fun b=>3≤ b.card),a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆Finset.univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ Finset.univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ Finset.univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (hsurj : ∀ c : Fin 6,1≤ cSz6 c3 c)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 c3 a→ ∀ A : ↑L3,c3 A=a →
      cWt6 c3 a < cWt6 c3 b+A.1.card→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 d →
      ∀ A : ↑L3,c3 A=a→ ∀ C : ↑L3,c3 C=d →
      C.1.card*(cWt6 c3 d - C.1.card) < A.1.card*cWt6 c3 b →
      ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6),a≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 b →
      ∀ A : ↑L3,c3 A=a→ A.1.card=4→ ∀ C : ↑L3,c3 C=b→ C.1.card=3 →
      3 < cWt6 c3 b→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (L3c wl cb1 cb2 I : ℕ) (szs6 ws6 : ℕ→ ℕ)
    (hL3c : L3.card=L3c) (hL3_ge2 : 2≤ L3c)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hwl : ws6 5=wl) (hwl_lt8 : wl < 8)
    (hcb1_lt5 : cb1 < 5) (hcb2_valid : cb2=99∨cb2 < 5)
    (hb₁c : ∃ h1 : b₁∈L3,c3 ⟨b₁,h1⟩=c6 ⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c3 ⟨b₂,h2⟩=c6 ⟨k6R2 cb2,by unfold k6R2;simp only [Nat.beq_eq];split_ifs <;> omega⟩)
    (hI : (b₁∩b₂).card=I)
    (vstar : Option (Fin 13)) (Vact : B13)
    (hVact_disj : Disjoint Vact (b₁∩b₂))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if v∈cS c3 (c6 5) then 6 else 7)
    (useU01 hasStar useO10 : Bool) (avfMode csAvf o10c : ℕ)
    (hU01 : useU01=true →
      ((cS c3 (c6 5))∩((Finset.univ \ cS c3 (c6 0))∩(Finset.univ \ cS c3 (c6 1)))).card≤ 1)
    (hAvf1 : avfMode=1→ ∃ w : Fin 13,(L3.filter fun b=>w∈b).card=0∧vstar=some w)
    (hAvf2 : avfMode=2→ ∃ w : Fin 13,(L3.filter fun b=>w∈b).card=1∧w∈cS c3 (c6 5))
    (hAvf3 : avfMode=3→ ∃ (hcs : csAvf < 5) (w : Fin 13),
      (L3.filter fun b=>w∈b).card=1∧w∈cS c3 (c6 ⟨csAvf,by omega⟩))
    (ho10c_lt : useO10=true→ o10c < 5)
    (rows : List K6TRow) (D : ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ)) (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ)) (capOf : ℕ→ ℕ→ FastCap)
    (hvalid : ∀ v∈Vact,
      validSig (mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩))
        (if v∈cS c3 (c6 5) then 1 else 0)
        (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)
        (decide (vstar=some v))=true)
    (hstar_card : hasStar=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1)
    (ho10_card : ∀ ho : useO10=true,
      1≤ (Vact.filter fun v=>(!(decide (vstar=some v)) &&
        Nat.beq (L3.filter fun b=>v∈b).card 1 &&
        Nat.beq ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card 0 &&
        Nat.beq (if v∈cS c3 (c6 5) then 1 else 0) 0 &&
        decide (v∈cS c3 (c6 ⟨o10c,by have:=ho10c_lt ho;omega⟩)))=true).card)
    (hsig : checkK6SigTableFast rows cb1 cb2 avfMode csAvf o10c useO10 szs6 ws6 validSig tyOf=true)
    (hflow : checkFlowTable 5 rows.length D
      (fun i=>(rows.getD i k6Dflt).nd)
      (fun i c=>(rows.getD i k6Dflt).cAllow c)
      (fun i c=>(rows.getD i k6Dflt).cPairG c)
      (fun i c=>(rows.getD i k6Dflt).cAvf c)
      (fun i c=>(rows.getD i k6Dflt).cPrev c)
      (fun i c=>(rows.getD i k6Dflt).cSc c)
      (fun i c=>(rows.getD i k6Dflt).cX c)=true)
    (hcap_chk : checkAllCapFastK6 rows 143 L3c 2 D ws6
      (k6AN cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c)
      (k6BN L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10)
      hInfeas cHucInfeas capOf=true) :
    False:=by
  let rowD (i : ℕ) : K6TRow:=rows.getD i k6Dflt
  have hrowD_eq : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩:=fun i hi=>by
    dsimp only [rowD];simp [List.getD_eq_getElem?_getD,hi]
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra hnot;push Not at hnot;have:=hrest3 b hbL hnot.1 hnot.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hn4 : (L.filter fun b=>b.card=4).card=2:=by rw [hL4_eq,card_pair hne12]
  have hwc_eq : ∀ i : Fin 6,(cS c3 (c6 i)).card=ws6 i.1:=fun i =>
    (cScW6 c3 hc3 (c6 i)).trans (hws6 i)
  have hcb2r_lt : k6R2 cb2 < 6:=by unfold k6R2;rcases hcb2_valid with rfl | h;decide;rw [if_neg (by simp [Nat.beq_eq];omega)];omega
  let m5 (v : Fin 13) : ℕ:=mask5Of fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)
  let sl (v : Fin 13) : ℕ:=if v∈cS c3 (c6 5) then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  let isS (v : Fin 13) : Bool:=decide (vstar=some v)
  let ty (v : Fin 13) : ℕ:=tyOf (m5 v) (sl v) (b4id v) (isS v)
  have hsig_v : ∀ v∈Vact,
      let i:=ty v
      let t:=rowD i
      let d3:=pop5 (m5 v)+sl v
      let d4:=if b4id v=0 then 0 else 1
      let d2:=12 - 2*d3 - d4
      let rem:=if isS v then (if sl v=1 then 7 else 8) else (if sl v=1 then 6 else 7)
      i < rows.length∧t.d3=d3∧t.d4=d4∧t.sl=sl v∧t.isS=isS v∧
      ((Nat.beq cb2 99||!Nat.beq cb1 cb2)=true→ t.b4=b4id v)∧
      d2 - t.nd≤ rem∧
      ∀ c : Fin 5,t.inC c.1=Nat.testBit (m5 v) c.1∧
        (t.cAllow c.1=true→ Nat.testBit (m5 v) c.1=false∧
          t.cAvf c.1≤ k6AB szs6 ws6 cb1 cb2 avfMode csAvf o10c useO10 (m5 v) (sl v) (b4id v) (isS v) c.1):=by
    intro v hv
    have hm_lt : m5 v < 32:=mask5Of_lt _
    have hsl_lt : sl v < 2:=by dsimp only [sl];split_ifs <;> omega
    have hb4_lt : b4id v < 3:=by dsimp only [b4id];split_ifs <;> omega
    have hval:=hvalid v hv
    have hchk:=hsig
    unfold checkK6SigTableFast at hchk
    simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hchk
    have h1:=hchk (m5 v) hm_lt (sl v) hsl_lt (b4id v) hb4_lt (isS v) (by cases isS v <;> simp)
    rw [if_pos hval] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,beq_iff_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at h1
    refine ⟨h1.1.1.1.1.1.1.1,h1.1.1.1.1.1.1.2,h1.1.1.1.1.1.2,h1.1.1.1.1.2,h1.1.1.1.2,?_,h1.1.2,fun c=>?_⟩
    · intro hsp;have hb:=h1.1.1.2;rw [if_pos hsp] at hb;exact Nat.beq_eq.mp hb
    · have hc:=h1.2 c.1 c.2
      refine ⟨hc.1,fun hal=>?_⟩
      have hc2:=hc.2;rw [if_pos hal] at hc2
      simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq] at hc2
      exact hc2
  have hd3_v : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=pop5 (m5 v)+sl v:=fun v _=>by
    rw [d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v,pop5_mask5Of]
  have hd4_v : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=if b4id v=0 then 0 else 1:=by
    intro v hv
    have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
    rw [hL4_eq];dsimp only [b4id]
    by_cases h1 : v∈b₁
    · have h2 : v∉b₂:=fun h2=>hnot12 ⟨h1,h2⟩
      have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₁}:=by
        ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
        · rintro ⟨rfl | rfl,hb⟩;rfl;exact absurd hb h2
        · rintro rfl;exact ⟨Or.inl rfl,h1⟩
      rw [heq,card_singleton];simp [h1]
    · by_cases h2 : v∈b₂
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)={b₂}:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
          · rintro ⟨rfl | rfl,hb⟩;exact absurd hb h1;rfl
          · rintro rfl;exact ⟨Or.inr rfl,h2⟩
        rw [heq,card_singleton];simp [h1,h2]
      · have heq : ({b₁,b₂} : Finset B13).filter (fun b=>v∈b)=∅:=by
          ext b;simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false,not_and]
          rintro (rfl | rfl);exact h1;exact h2
        rw [heq,card_empty];simp [h1,h2]
  have hd3_eq : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3:=fun v hv =>
    (hd3_v v hv).trans (hsig_v v hv).2.1.symm
  have hd4_eq : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4:=fun v hv =>
    (hd4_v v hv).trans (hsig_v v hv).2.2.1.symm
  have hsl_eq : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c3 (c6 5) then 1 else 0:=fun v hv =>
    (hsig_v v hv).2.2.2.1
  have hinCB : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (c6 ⟨c.1,by omega⟩):=fun v hv c=>by
    rw [((hsig_v v hv).2.2.2.2.2.2.2 c).1,testBit_mask5Of]
  have hb4id_eq : (Nat.beq cb2 99||!Nat.beq cb1 cb2)=true→ ∀ v∈Vact,
      ((rowD (ty v)).b4=1↔ v∈b₁)∧((rowD (ty v)).b4=2↔ v∈b₂):=fun hsp v hv=>by
    have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
    have h4:=(hsig_v v hv).2.2.2.2.2.1 hsp
    dsimp only [b4id] at h4
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · exact absurd ⟨h1,h2⟩ hnot12
    · simp [h4,h1,h2]
    · simp [h4,h1,h2]
    · simp [h4,h1,h2]
  have hallow_disj : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (c6 ⟨c.1,by omega⟩):=fun v hv c hal hm=>by
    have htb:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).1
    have ht:=(testBit_mask5Of (fun c' : Fin 5=>v∈cS c3 (c6 ⟨c'.1,by omega⟩)) c).mpr hm
    rw [ht] at htb;exact absurd htb (by decide)
  have hstar_card' : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1:=fun hs=>by
    have heq : Vact.filter (fun v=>(rowD (ty v)).isS=true)=Vact.filter (fun v=>decide (vstar=some v)=true):=by
      ext v;simp only [mem_filter]
      exact ⟨fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.1).symm.trans h⟩,
        fun ⟨hv,h⟩=>⟨hv,((hsig_v v hv).2.2.2.2.1).trans h⟩⟩
    rw [heq];exact hstar_card hs
  have ho10_card' : useO10=true →
      1≤ (Vact.filter fun v=>(!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
        Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c)=true).card:=fun ho=>by
    have hlt:=ho10c_lt ho
    have heq : Vact.filter (fun v=>(!(rowD (ty v)).isS&&Nat.beq (rowD (ty v)).d3 1 &&
        Nat.beq (rowD (ty v)).d4 0&&Nat.beq (rowD (ty v)).sl 0&&(rowD (ty v)).inC o10c)=true) =
        Vact.filter (fun v=>(!(decide (vstar=some v)) &&
          Nat.beq (L3.filter fun b=>v∈b).card 1 &&
          Nat.beq ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card 0 &&
          Nat.beq (if v∈cS c3 (c6 5) then 1 else 0) 0 &&
          decide (v∈cS c3 (c6 ⟨o10c,by have:=ho10c_lt ho;omega⟩)))=true):=by
      ext v;simp only [mem_filter,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,decide_eq_true_eq]
      refine ⟨fun ⟨hv,⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩⟩=>⟨hv,?_⟩,fun ⟨hv,⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩⟩=>⟨hv,?_⟩⟩
      · exact ⟨⟨⟨⟨by have hs:=(hsig_v v hv).2.2.2.2.1;dsimp only [isS] at hs;rw [← hs];exact h1,(hd3_eq v hv).trans h2⟩,(hd4_eq v hv).trans h3⟩,
          (hsl_eq v hv).symm.trans h4⟩,(hinCB v hv ⟨o10c,hlt⟩).mp h5⟩
      · exact ⟨⟨⟨⟨by have hs:=(hsig_v v hv).2.2.2.2.1;dsimp only [isS] at hs;rw [hs];exact h1,(hd3_eq v hv).symm.trans h2⟩,(hd4_eq v hv).symm.trans h3⟩,
          (hsl_eq v hv).trans h4⟩,(hinCB v hv ⟨o10c,hlt⟩).mpr h5⟩
    rw [heq];exact ho10_card ho
  have hcan_hit:=k6CanHit_sound hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj
    cb1 cb2 (by omega) hcb2r_lt hb₁c hb₂c szs6 ws6 hsz6 hws6 hsurj hhit1 hhit2 hhit3
  have havf : ∀ v∈Vact,∀ c : Fin 5,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c6 ⟨c.1,by omega⟩))).card:=by
    intro v hv c hal
    have hv_nc:=hallow_disj v hv c hal
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hav_le:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).2
    let predN (f : ℕ) : Bool :=
      f != c.1 &&
      (if Nat.blt f 5 then Nat.testBit (m5 v) f else Nat.beq (sl v) 1) &&
      let bsz:=if (Nat.beq (b4id v) 1&&Nat.beq f cb1)||(Nat.beq (b4id v) 2&&Nat.beq f (k6R2 cb2)) then 4 else 3
      k6CH szs6 ws6 (k6N4 cb1 cb2) f c.1 bsz
    let Fcols : Finset (Fin 6):=Finset.univ.filter fun f : Fin 6=>predN f.1=true
    have hFcols_card : Fcols.card=k6Bn szs6 ws6 cb1 cb2 (m5 v) (sl v) (b4id v) c.1:=by
      unfold k6Bn
      have h1 : Fcols.card=∑ f : Fin 6,if predN f.1=true then 1 else 0:=by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      have hcp : ∀ (g : ℕ→ Bool),(List.range 6).countP g=∑ f : Fin 6,if g f.1=true then 1 else 0:=fun g=>by
        rw [Fin.sum_univ_six]
        simp only [List.range_succ,List.range_zero,List.nil_append,List.countP_append,List.countP_cons,
          List.countP_nil,Fin.val_zero,Fin.val_one,Fin.val_two]
        have h3 : (3 : Fin 6).1=3:=rfl;have h4 : (4 : Fin 6).1=4:=rfl;have h5 : (5 : Fin 6).1=5:=rfl
        rw [h3,h4,h5];simp only [Nat.zero_add]
      exact h1.trans (hcp predN).symm
    have hFcols_hit : ∀ f∈Fcols,∃ A : ↑L3,c3 A=c6 f∧v∈A.1∧
        (A.1∩cS c3 (c6 ⟨c.1,by omega⟩)).Nonempty:=by
      intro f hf
      have hp : predN f.1=true:=(mem_filter.mp hf).2
      dsimp only [predN] at hp
      simp only [Bool.and_eq_true,bne_iff_ne] at hp
      have hv_in : v∈cS c3 (c6 f):=by
        by_cases hlt : f.1 < 5
        · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte] at hp
          exact (testBit_mask5Of (fun c' : Fin 5=>v∈cS c3 (c6 ⟨c'.1,by omega⟩)) ⟨f.1,hlt⟩).mp hp.1.2
        · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte,Nat.beq_eq] at hp
          have hf5 : f=5:=Fin.ext (by omega)
          subst hf5;dsimp only [sl] at hp;by_contra hnm;rw [if_neg hnm] at hp;omega
      obtain ⟨A,hAf,hvA⟩:=mcS.mp hv_in
      have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
      have hA_card_eq : A.1.card=if (Nat.beq (b4id v) 1&&Nat.beq f.1 cb1)||(Nat.beq (b4id v) 2&&Nat.beq f.1 (k6R2 cb2)) then 4 else 3:=by
        have hAL:=((mL3i hL3_def).mp A.2).1
        have hA3:=((mL3i hL3_def).mp A.2).2
        obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
        by_cases hA1 : A.1=b₁
        · have hvb1 : v∈b₁:=hA1 ▸ hvA
          have hb41 : b4id v=1:=by dsimp only [b4id];rw [if_pos hvb1]
          have hf1 : f.1=cb1:=by
            have : c6 f=c6 ⟨cb1,by omega⟩:=hAf.symm.trans ((congrArg c3 (Subtype.ext hA1)).trans hc1)
            exact congrArg Fin.val (hc6_inj this)
          rw [hA1,hb₁4,hb41,hf1];simp
        · by_cases hA2 : A.1=b₂
          · have hvb2 : v∈b₂:=hA2 ▸ hvA
            have hvnb1 : v∉b₁:=fun h=>hnot12 ⟨h,hvb2⟩
            have hb42 : b4id v=2:=by dsimp only [b4id];rw [if_neg hvnb1,if_pos hvb2]
            have hf2 : f.1=k6R2 cb2:=by
              have : c6 f=c6 ⟨k6R2 cb2,hcb2r_lt⟩:=hAf.symm.trans ((congrArg c3 (Subtype.ext hA2)).trans hc2)
              exact congrArg Fin.val (hc6_inj this)
            rw [hA2,hb₂4,hb42,hf2];simp
          · have hA3e : A.1.card=3:=by have:=hrest3 A.1 hAL hA1 hA2;omega
            have hcond_f : ((Nat.beq (b4id v) 1&&Nat.beq f.1 cb1)||(Nat.beq (b4id v) 2&&Nat.beq f.1 (k6R2 cb2)))=false:=by
              by_contra htr;simp only [Bool.not_eq_false,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at htr
              rcases htr with ⟨hb41,hf1⟩ | ⟨hb42,hf2⟩
              · have hvb1 : v∈b₁:=by dsimp only [b4id] at hb41;by_contra hnm;rw [if_neg hnm] at hb41;split_ifs at hb41 <;> omega
                have hc_eq : c3 A=c3 ⟨b₁,h1⟩:=hAf.trans ((congrArg c6 (Fin.ext hf1)).trans hc1.symm)
                exact hc3 A ⟨b₁,h1⟩ (fun h=>hA1 (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨hvA,hvb1⟩⟩ hc_eq
              · have hvb2 : v∈b₂:=by
                  dsimp only [b4id] at hb42
                  by_cases h1' : v∈b₁
                  · rw [if_pos h1'] at hb42;omega
                  · rw [if_neg h1'] at hb42;by_contra hnm;rw [if_neg hnm] at hb42;omega
                have hc_eq : c3 A=c3 ⟨b₂,h2⟩:=hAf.trans ((congrArg c6 (Fin.ext hf2)).trans hc2.symm)
                exact hc3 A ⟨b₂,h2⟩ (fun h=>hA2 (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨hvA,hvb2⟩⟩ hc_eq
            rw [hcond_f];simp [hA3e]
      obtain ⟨B,hBc,x,hx⟩:=hcan_hit f ⟨c.1,by omega⟩ A.1.card A hAf rfl (hA_card_eq ▸ hp.2)
      exact ⟨A,hAf,hvA,x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩⟩⟩
    have hraw:=wsq_avail_k6 L hL3_def hlin c3 c6 hc6_inj ws6 hwc_eq v c hv_nc Fcols hFcols_hit
    rw [hFcols_card] at hraw
    unfold k6AB at hav_le
    dsimp only at hav_le
    by_cases hfl1 : ((Nat.beq avfMode 1&&!isS v)||(Nat.beq avfMode 2&&Nat.beq (sl v) 0) ||
        (Nat.beq avfMode 3&&!Nat.testBit (m5 v) csAvf&&c.1 != csAvf) ||
        (useO10&&!Nat.testBit (m5 v) o10c&&c.1 != o10c))=true
    · rw [if_pos hfl1] at hav_le
      have hge1 : 1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c6 ⟨c.1,by omega⟩))).card:=by
        simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,bne_iff_ne] at hfl1
        rcases hfl1 with ((⟨hM1,hns⟩ | ⟨hM2,hsl0⟩) | ⟨⟨hM3,hncs⟩,hcne⟩) | ⟨⟨hO,hno10⟩,hcne⟩
        · obtain ⟨w,hw0,hwv⟩:=hAvf1 hM1
          have hvw : v≠w:=fun h=>by
            subst h;dsimp only [isS] at hns;rw [hwv] at hns;simp at hns
          exact avf_ge_one_of_d3_zero L hL3_def hsize hcov c3 (c6 ⟨c.1,by omega⟩) w v hw0 hvw hv_nc
        · obtain ⟨w,hw1,hwc5⟩:=hAvf2 hM2
          have hv_nc5 : v∉cS c3 (c6 5):=fun h=>by dsimp only [sl] at hsl0;rw [if_pos h] at hsl0;omega
          have hne5 : c6 ⟨c.1,by omega⟩≠c6 5:=fun h=>by have:=congrArg Fin.val (hc6_inj h);dsimp at this;omega
          exact avf_ge_one_of_d3_one L hL3_def hsize hcov c3 (c6 5) (c6 ⟨c.1,by omega⟩) hne5 w v hw1 hwc5 hv_nc5 hv_nc
        · obtain ⟨hcs,w,hw1,hwc0⟩:=hAvf3 hM3
          have hv_nc0 : v∉cS c3 (c6 ⟨csAvf,by omega⟩):=fun h=>by
            have:=(testBit_mask5Of (fun c' : Fin 5=>v∈cS c3 (c6 ⟨c'.1,by omega⟩)) ⟨csAvf,hcs⟩).mpr h
            rw [this] at hncs;exact absurd hncs (by decide)
          have hne0 : c6 ⟨c.1,by omega⟩≠c6 ⟨csAvf,by omega⟩:=fun h =>
            hcne (congrArg Fin.val (hc6_inj h))
          exact avf_ge_one_of_d3_one L hL3_def hsize hcov c3 (c6 ⟨csAvf,by omega⟩) (c6 ⟨c.1,by omega⟩) hne0 w v hw1 hwc0 hv_nc0 hv_nc
        · have hlt:=ho10c_lt hO
          obtain ⟨w,hw_mem⟩:=card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (ho10_card hO))
          simp only [mem_filter,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at hw_mem
          have hw1 : (L3.filter fun b=>w∈b).card=1:=hw_mem.2.1.1.1.2
          have hwc0 : w∈cS c3 (c6 ⟨o10c,by omega⟩):=hw_mem.2.2
          have hv_nc0 : v∉cS c3 (c6 ⟨o10c,by omega⟩):=fun h=>by
            have:=(testBit_mask5Of (fun c' : Fin 5=>v∈cS c3 (c6 ⟨c'.1,by omega⟩)) ⟨o10c,hlt⟩).mpr h
            rw [this] at hno10;exact absurd hno10 (by decide)
          have hne0 : c6 ⟨c.1,by omega⟩≠c6 ⟨o10c,by omega⟩:=fun h =>
            hcne (congrArg Fin.val (hc6_inj h))
          exact avf_ge_one_of_d3_one L hL3_def hsize hcov c3 (c6 ⟨o10c,by omega⟩) (c6 ⟨c.1,by omega⟩) hne0 w v hw1 hwc0 hv_nc0 hv_nc
      have hraw_le : (12 - 2*(pop5 (m5 v)+sl v) - (if Nat.beq (b4id v) 0 then 0 else 1)) +
          k6Bn szs6 ws6 cb1 cb2 (m5 v) (sl v) (b4id v) c.1 - ws6 c.1 ≤
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c6 ⟨c.1,by omega⟩))).card:=by
        by_cases hb0 : b4id v=0
        · rw [if_pos (Nat.beq_eq.mpr hb0)];rw [if_pos hb0] at hdeg;omega
        · rw [if_neg (fun h=>hb0 (Nat.beq_eq.mp h))];rw [if_neg hb0] at hdeg;omega
      omega
    · rw [if_neg hfl1] at hav_le
      by_cases hb0 : b4id v=0
      · rw [if_pos (Nat.beq_eq.mpr hb0)] at hav_le;rw [if_pos hb0] at hdeg;omega
      · rw [if_neg (fun h=>hb0 (Nat.beq_eq.mp h))] at hav_le;rw [if_neg hb0] at hdeg;omega
  have hnd_Vact : ∀ v∈Vact,(L.filter fun e=>e.card=2∧v∈e).card - (rowD (ty v)).nd ≤
      if vstar=some v then (if v∈cS c3 (c6 5) then 7 else 8)
      else (if v∈cS c3 (c6 5) then 6 else 7):=by
    intro v hv
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hrem:=(hsig_v v hv).2.2.2.2.2.2.1
    dsimp only [isS,sl] at hrem hdeg
    by_cases hvs : vstar=some v <;> by_cases hslm : v∈cS c3 (c6 5) <;>
      simp [hvs,hslm] at hrem hdeg ⊢ <;> omega
  have hFlow_unp:=hflow
  unfold checkFlowTable at hFlow_unp
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow_unp
  have hXT_le : ∀ i < rows.length,∀ c < 5,(rowD i).cX c≤ D:=fun i hi c hc =>
    ((hFlow_unp.2 i hi).2 c hc).1
  have hsc_le_avf : ∀ i < rows.length,∀ c < 5,(rowD i).cAllow c=true →
      (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c:=fun i hi c hc hal=>by
    have h1:=((hFlow_unp.2 i hi).2 c hc).2
    rw [if_pos hal] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h1
    exact h1.1.2
  have hbase : ∀ r : ℕ,∑ v∈Vact,k6BA cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c rowD r (ty v) ≤
      k6BB L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10 r :=
    hbase_k6_surj L hL3_def hsize hlin hcov hd3_le5 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
      c3 hc3 c6 hc6_inj L3c wl cb1 cb2 I szs6 ws6 hL3c hwl
      hcb1_lt5 hcb2r_lt hcb2_valid hb₁c hb₂c hI hsz6 hws6 hsurj hhit1 hhit2 hhit3 Vact hVact_disj
      (fun v hv_nV _=>hnd_out v hv_nV)
      useU01 hasStar useO10 o10c hU01 rowD ty hd3_eq hd4_eq hsl_eq hinCB hb4id_eq hstar_card' ho10_card'
  subst hL3_def
  have hcap:=hCap6 L hsize hlin hcov hb4 c3 (fun c : Fin 5=>c6 ⟨c.1,by omega⟩)
    (fun c : Fin 5=>ws6 c.1) ws6 (fun c=>hwc_eq ⟨c.1,by omega⟩) (fun _=>rfl)
    L3c 2 hL3c hn4 Vact rows 143 D ty (fun v hv=>(hsig_v v hv).1)
    rowD hrowD_eq hd3_eq hd4_eq hinCB hallow_disj hXT_le hsc_le_avf havf
    (k6BA cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c rowD)
    (k6BB L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10) hbase
    (k6AN cb1 cb2 szs6 ws6 useU01 hasStar useO10 o10c)
    (k6BN L3c wl cb1 cb2 I szs6 ws6 useU01 hasStar useO10)
    (fun i hi r=>by unfold k6BA;rw [← hrowD_eq i hi])
    (fun _=>rfl)
    hInfeas cHucInfeas capOf hcap_chk
  exact cDS L hMcore (m:=5) (by decide)
    c3 hc3 (c6 5) (fun c : Fin 5=>c6 ⟨c.1,by omega⟩)
    (fun a b h=>Fin.ext (by have:=congrArg Fin.val (hc6_inj h);exact this))
    (fun c h=>by have h1:=congrArg Fin.val (hc6_inj h);dsimp only at h1;exact absurd h1 (by have:=c.2;omega))
    (fun c : Fin 5=>ws6 c.1) (fun c=>hwc_eq ⟨c.1,by omega⟩)
    (by rw [hwc_eq 5];exact show ws6 5 < 13 - 5 by rw [hwl];omega)
    vstar Vact rows.length D ty (fun v hv=>(hsig_v v hv).1)
    (fun i=>(rowD i).nd) (fun i c=>(rowD i).cAllow c) (fun i c=>(rowD i).cPairG c)
    (fun i c=>(rowD i).cAvf c) (fun i c=>(rowD i).cPrev c) (fun i c=>(rowD i).cSc c) (fun i c=>(rowD i).cX c)
    hflow hnd_Vact (fun v hv=>by have h:=hnd_out v hv;split_ifs at h ⊢ <;> omega) hallow_disj havf hcap
private def pairsOf : List ℕ→ List (ℕ × ℕ)
  | r :: v :: rest=>(r,v) :: pairsOf rest
  | _=>[]
private abbrev p:=pairsOf
private abbrev Fu:=FastCap.univ
private abbrev Fb:=FastCap.byHuc
end K6Eng


section
open Finset K6Eng
open scoped Classical


private lemma k6_profile_setup {L L3 : Finset B13}
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hne12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4) (hrest3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6)
    (hsurj_ex : ∀ c : Fin 6, ∃ B : ↑L3, c3 B = c)
    (cb1F cb2F : Fin 6) (hcb1c : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 cb1F) (hcb2c : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 cb2F)
    (szs6 : ℕ → ℕ) (hsz6 : ∀ i : Fin 6, cSz6 c3 (c6 i) = szs6 i.1) :
    (∀ c : Fin 6, 1 ≤ cSz6 c3 c) ∧
    (L3.card = szs6 0 + szs6 1 + szs6 2 + szs6 3 + szs6 4 + szs6 5) ∧
    (∀ i : Fin 6, cWt6 c3 (c6 i) = 3 * szs6 i.1 + (if i = cb1F then 1 else 0) + (if i = cb2F then 1 else 0)) ∧
    (∃ h1 : b₁ ∈ L3, c3 ⟨b₁, h1⟩ = c6 cb1F) ∧ (∃ h2 : b₂ ∈ L3, c3 ⟨b₂, h2⟩ = c6 cb2F) := by
  have hb₁L3 : b₁ ∈ L3 := (mL3i hL3_def).mpr ⟨hb₁L, by omega⟩
  have hb₂L3 : b₂ ∈ L3 := (mL3i hL3_def).mpr ⟨hb₂L, by omega⟩
  have hsurj1 : ∀ c : Fin 6, 1 ≤ cSz6 c3 c := fun c => by
    obtain ⟨B, hB⟩ := hsurj_ex c; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
  have hL3sum : L3.card = szs6 0 + szs6 1 + szs6 2 + szs6 3 + szs6 4 + szs6 5 := by
    have hbij := Finite.injective_iff_bijective.mp hc6_inj
    have h1 : L3.card = ∑ c : Fin 6, cSz6 c3 c := by
      have := Finset.card_eq_sum_card_fiberwise (f := c3) (s := (Finset.univ : Finset (↑L3))) (t := Finset.univ) (fun _ _ => mem_univ _)
      simpa [cSz6] using this
    have h2 : ∑ c : Fin 6, cSz6 c3 c = ∑ i : Fin 6, cSz6 c3 (c6 i) :=
      (Fintype.sum_bijective c6 hbij _ _ (fun _ => rfl)).symm
    rw [h1, h2, Fin.sum_univ_six, hsz6 0, hsz6 1, hsz6 2, hsz6 3, hsz6 4, hsz6 5]; rfl
  have hwc : ∀ i : Fin 6, cWt6 c3 (c6 i) = 3 * szs6 i.1 + (if i = cb1F then 1 else 0) + (if i = cb2F then 1 else 0) := fun i => by
    rw [← hsz6 i]; unfold cWt6 cSz6
    have hsplit : ∀ B ∈ Finset.univ.filter (fun B : ↑L3 => c3 B = c6 i),
        B.1.card = 3 + (if B = ⟨b₁, hb₁L3⟩ then 1 else 0) + (if B = ⟨b₂, hb₂L3⟩ then 1 else 0) := fun B _ => by
      by_cases h1 : B.1 = b₁
      · have hB1 : B = ⟨b₁, hb₁L3⟩ := Subtype.ext h1
        have hB2 : B ≠ ⟨b₂, hb₂L3⟩ := fun h => hne12 (h1.symm.trans (congrArg Subtype.val h))
        simp [hB1, hB2, h1, hb₁4, hne12]
      · by_cases h2 : B.1 = b₂
        · have hB2 : B = ⟨b₂, hb₂L3⟩ := Subtype.ext h2
          have hB1 : B ≠ ⟨b₁, hb₁L3⟩ := fun h => h1 (congrArg Subtype.val h)
          simp [hB1, hB2, h2, hb₂4, hne12.symm]
        · have hB1 : B ≠ ⟨b₁, hb₁L3⟩ := fun h => h1 (congrArg Subtype.val h)
          have hB2 : B ≠ ⟨b₂, hb₂L3⟩ := fun h => h2 (congrArg Subtype.val h)
          have h3 := ((mL3i hL3_def).mp B.2).2
          have hle := hrest3 B.1 ((mL3i hL3_def).mp B.2).1 h1 h2
          simp [hB1, hB2]; omega
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', sum_ite_eq']
    have e1 : c3 ⟨b₁, hb₁L3⟩ = c6 i ↔ i = cb1F := by
      rw [hcb1c hb₁L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    have e2 : c3 ⟨b₂, hb₂L3⟩ = c6 i ↔ i = cb2F := by
      rw [hcb2c hb₂L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    simp only [mem_filter, mem_univ, true_and, e1, e2]; ring
  exact ⟨hsurj1, hL3sum, hwc, ⟨hb₁L3, hcb1c hb₁L3⟩, ⟨hb₂L3, hcb2c hb₂L3⟩⟩

private lemma k6_swap_inj (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6) (a b : Fin 6) :
    Function.Injective (fun i : Fin 6 => if i = a then c6 b else if i = b then c6 a else c6 i) := by
  intro x y hxy; dsimp only at hxy
  split_ifs at hxy <;> have h := hc6_inj hxy <;> subst_vars <;> first | rfl | contradiction

private lemma k6_d3_1_mem_color {L3 : Finset B13}
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6)
    (v : Fin 13) (hd3 : (L3.filter fun b => v ∈ b).card = 1) (hnsl : v ∉ cS c3 (c6 5)) :
    ∃ c : Fin 5, v ∈ cS c3 (c6 ⟨c.1, by omega⟩) ∧
      mask5Of (fun j : Fin 5 => v ∈ cS c3 (c6 ⟨j.1, by omega⟩)) = 2 ^ c.1 := by
  have hcnt := d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v
  rw [hd3, if_neg hnsl, add_zero] at hcnt
  have hne : (Finset.univ.filter fun j : Fin 5 => v ∈ cS c3 (c6 ⟨j.1, by omega⟩)).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := hne
  have hvS : v ∈ cS c3 (c6 ⟨c.1, by omega⟩) := (mem_filter.mp hc).2
  have hsing : (Finset.univ.filter fun j : Fin 5 => v ∈ cS c3 (c6 ⟨j.1, by omega⟩)) = {c} :=
    (eq_of_subset_of_card_le (by intro x hx; rw [mem_singleton.mp hx]; exact hc) (by rw [card_singleton]; omega)).symm
  have honly : ∀ j : Fin 5, v ∈ cS c3 (c6 ⟨j.1, by omega⟩) ↔ j = c := fun j => by
    have := Finset.ext_iff.mp hsing j; simpa using this
  refine ⟨c, hvS, ?_⟩
  unfold mask5Of
  have h0 := honly 0; have h1 := honly 1; have h2 := honly 2; have h3 := honly 3; have h4 := honly 4
  change v ∈ cS c3 (c6 0) ↔ _ at h0
  change v ∈ cS c3 (c6 1) ↔ _ at h1
  change v ∈ cS c3 (c6 2) ↔ _ at h2
  change v ∈ cS c3 (c6 3) ↔ _ at h3
  change v ∈ cS c3 (c6 4) ↔ _ at h4
  fin_cases c <;> simp [h0, h1, h2, h3, h4]

private lemma k6_all32_spec (P : ℕ → ℕ → ℕ → Bool)
    (h : ((List.range 32).all fun m5 => (List.range 2).all fun sl => (List.range 3).all fun b4 => P m5 sl b4) = true)
    (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3) :
    P m5 sl b4 = true := by
  simp only [List.all_eq_true, List.mem_range] at h
  exact h m5 hm sl hs b4 hb

private lemma k6_pop5_1_bit (c : ℕ) (hc : c < 5) (m5 : ℕ) (hm : m5 < 32)
    (hp : pop5 m5 = 1) (hb : Nat.testBit m5 c = true) : m5 = 2 ^ c := by
  have hall : ((List.range 5).all fun k => (List.range 32).all fun m =>
      !(Nat.beq (pop5 m) 1 && Nat.testBit m k) || Nat.beq m (2 ^ k)) = true := by rfl
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall c hc m5 hm
  rw [hp, hb] at h; simp only [Nat.beq_refl, Bool.and_self, Bool.not_true, Bool.false_or, Nat.beq_eq] at h; exact h

private lemma k6_vsig1_shape (cb1 cb2 : ℕ) (szs6 ws6 : ℕ → ℕ)
    (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (h : k6ValidSigStd cb1 cb2 1 szs6 ws6 m5 sl b4 true = true) :
    m5 = 0 ∧ sl = 1 ∧ b4 = 0 := by
  unfold k6ValidSigStd at h; dsimp only at h
  rw [if_pos (by decide : Nat.blt 1 9 = true), if_pos rfl, Bool.and_eq_true, Nat.beq_eq] at h
  have hc := k6_all32_spec (fun m s b => !Nat.beq (k6Rank m s b) 1 || (Nat.beq m 0 && Nat.beq s 1 && Nat.beq b 0)) rfl m5 hm sl hs b4 hb
  rw [h.2] at hc; simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

private lemma k6_vsig2_shape (cb1 cb2 : ℕ) (szs6 ws6 : ℕ → ℕ)
    (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (h : k6ValidSigStd cb1 cb2 2 szs6 ws6 m5 sl b4 true = true) :
    (m5 = 2 ∨ m5 = 4 ∨ m5 = 8 ∨ m5 = 16) ∧ sl = 0 ∧ b4 = 0 := by
  unfold k6ValidSigStd at h; dsimp only at h
  rw [if_pos (by decide : Nat.blt 2 9 = true), if_pos rfl, Bool.and_eq_true, Nat.beq_eq] at h
  have hc := k6_all32_spec (fun m s b => !Nat.beq (k6Rank m s b) 2 || ((Nat.beq m 2 || Nat.beq m 4 || Nat.beq m 8 || Nat.beq m 16) && Nat.beq s 0 && Nat.beq b 0)) rfl m5 hm sl hs b4 hb
  rw [h.2] at hc; simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
  refine ⟨?_, hc.1.2, hc.2⟩
  rcases hc.1.1 with ((a | a) | a) | a; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a))

private lemma k6_vsig2_pop1 (cb1 cb2 : ℕ) (szs6 ws6 : ℕ → ℕ)
    (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (h : k6ValidSigStd cb1 cb2 2 szs6 ws6 m5 sl b4 true = true) :
    pop5 m5 = 1 ∧ Nat.testBit m5 0 = false ∧ sl = 0 ∧ b4 = 0 := by
  obtain ⟨h1, h2, h3⟩ := k6_vsig2_shape cb1 cb2 szs6 ws6 m5 hm sl hs b4 hb h
  rcases h1 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, h2, h3⟩

private lemma k6_rk9_d2 (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (hr : k6Rank m5 sl b4 = 9) (hb4_le : (if Nat.beq b4 0 then 0 else 1) ≤ pop5 m5 + sl) :
    12 - 2 * (pop5 m5 + sl) - (if Nat.beq b4 0 then 0 else 1) ≤ 8 := by
  have hb0 : (if Nat.beq b4 0 then 0 else 1) = cond (Nat.beq b4 0) 0 1 := by cases Nat.beq b4 0 <;> rfl
  rw [hb0] at hb4_le ⊢
  have hc := k6_all32_spec (fun m s b => !(Nat.beq (k6Rank m s b) 9 && Nat.ble (cond (Nat.beq b 0) 0 1) (pop5 m + s)) || Nat.ble (12 - 2 * (pop5 m + s) - cond (Nat.beq b 0) 0 1) 8) rfl m5 hm sl hs b4 hb
  rw [hr, Nat.ble_eq.mpr hb4_le] at hc; simp only [Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or, Nat.ble_eq] at hc; exact hc

private lemma k6_rk_lt7_d2 (m5 : ℕ) (hm : m5 < 32) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (hr : k6Rank m5 sl b4 < 7) :
    9 ≤ 12 - 2 * (pop5 m5 + sl) - (if Nat.beq b4 0 then 0 else 1) := by
  have hb0 : (if Nat.beq b4 0 then 0 else 1) = cond (Nat.beq b4 0) 0 1 := by cases Nat.beq b4 0 <;> rfl
  rw [hb0]
  have hc := k6_all32_spec (fun m s b => !Nat.blt (k6Rank m s b) 7 || Nat.ble 9 (12 - 2 * (pop5 m + s) - cond (Nat.beq b 0) 0 1)) rfl m5 hm sl hs b4 hb
  rw [Nat.blt_eq.mpr hr] at hc; simp only [Bool.not_true, Bool.false_or, Nat.ble_eq] at hc; exact hc

private lemma k6_vstar_extract (Vact : B13) (vstar : Option (Fin 13))
    (h1 : (Vact.filter fun v => decide (vstar = some v) = true).card = 1) :
    ∃ v0 ∈ Vact, vstar = some v0 := by
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (Vact.filter fun v => decide (vstar = some v) = true).card)
  exact ⟨v0, (mem_filter.mp hv0).1, of_decide_eq_true (mem_filter.mp hv0).2⟩

private lemma k6_filter_some_card (Vact : B13) (v0 : Fin 13) (hv0 : v0 ∈ Vact) :
    (Vact.filter fun v => decide (some v0 = some v) = true).card = 1 := by
  have heq : Vact.filter (fun v => decide (some v0 = some v) = true) = {v0} := by
    ext v; simp only [mem_filter, decide_eq_true_eq, Option.some.injEq, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hv0, rfl⟩⟩
  rw [heq, card_singleton]

private def L0:=p [3,3,145,2]
private def L1:=p [3,4,145,3]
private def L2:=p [3,2,145,1]
private def L3:=p [3,1,6,2,14,2,145,2]
private def L4:=p [6,1,17,1,19,1,21,1,41,1,47,1,57,1,63,1,69,1,75,1,81,4,141,12,145,2]
private def L5:=p [53,1,65,1,141,2,144,1,146,1]
private def L6:=p [37,1,65,1,141,2,144,1,146,1]
private def L7:=p [17,1,21,1,57,1,141,2,144,3,146,2]
private def L8:=p [6,2,141,4,147,6]
private def L9:=p [3,4,17,4,19,4,21,4,143,8]
private def L10:=p [141,12,146,12]
private def L11:=p [17,2,19,1,21,2,57,1,141,2,143,14]
private def L12:=p [146,12]
private def L13:=p [141,20,143,20]
private def L14:=p [141,12,143,12]
private def L15:=p [143,12]
private def L16:=p [17,12,37,5,141,10]
private def L17:=p [12,5,19,28,141,10]
private def L18:=p [37,20,65,4,141,24]
private def L19:=p [53,17,65,7]
private def L20:=p [37,8,53,8,65,8,141,24]
private def L21:=p [6,7,14,1,17,11,19,16,37,5,65,16,141,16]
private def L22:=p [19,12,37,12,65,12,141,20,143,8]
private def L23:=p [21,12,37,12,53,12,141,20,143,8]
private def L24:=p [37,24,53,24,65,24,141,24,147,24]
private def L25:=p [37,16,53,16,65,16,141,16,147,8]
private def L26:=p [6,4,37,4,53,4,65,4,141,8]
private def L27:=p [6,360,13,72,84,144]
private def L28:=p [3,8,6,10,14,30]
private def L29:=p [17,8,19,8,21,8,77,8,81,8,141,40]
private def L30:=p [17,8,19,8,21,8,77,8,81,8,141,16]
private def L31:=p [3,6,77,6,80,1,141,2]
private def L32:=p [3,8]
private def L33:=p [19,12,53,7,141,19,142,19]
private def L34:=p [17,7,53,13,65,7,69,5,141,15,142,25]
private def L35:=p [3,1]
private def L36:=p [6,10,65,26,69,24]
private def L37:=p [17,8,53,16,141,24,142,16]
private def L38:=p [19,8,65,16,141,16]
private def L39:=p [37,8,53,8,65,8,83,8,141,24,142,16]
private def L40:=p [53,24,65,24,141,24,142,24]
private def L41:=p [37,12,53,12,65,12]
private def L42:=p [6,288,37,288,53,288,65,288]
private def L43:=p [3,2,14,6]
private def L44:=p [17,24,53,24,65,24,141,48,142,24]
private def L45:=p [3,24,17,72,19,72,21,72,47,24,77,168,141,192,142,96]
private def L46:=p [3,6,77,6,80,6,141,6,142,6]
private def L47:=p [3,3,14,1,19,4]
private def L48:=p [3,2,13,1]
private def L49:=p [17,12,37,4,141,16,142,16]
private def L50:=p [17,12,37,1,53,7,65,13,141,16,142,26]
private def L51:=p [17,8,37,8,53,8,141,24,142,16]
private def L52:=p [17,4,19,4,65,16,141,16]
private def L53:=p [37,24,65,24,141,24,142,24]
private def L54:=p [12,1,21,2,141,2]
private def L55:=p [17,3,53,6]
private def L56:=p [12,36,17,36,141,36,142,36]
private def L57:=p [17,6,37,6,141,12,142,12]
private def L58:=p [17,4,21,1,53,3,65,4,69,1,141,7,142,7]
private def L59:=p [37,4,53,4,65,4,83,4,141,12,142,8]
private def L60:=p [37,12,53,12,141,12,142,12]
private def L61:=p [37,6,53,6,65,6]
private def L62:=p [6,144,37,144,53,144,65,144]
private def L63:=p [3,1,14,3]
private def L64:=p [17,12,53,12,65,12,141,24,142,12]
private def L65:=p [3,12,17,36,19,36,21,36,47,12,77,84,141,96,142,48]
private def L66:=p [3,3,77,3,80,3,141,3,142,3]
private def L67:=p [3,4]
private def L68:=p [6,50,17,30,19,30,21,30,63,90,141,290,142,200,145,45]
private def L69:=p [19,1,37,1,65,1,141,2,142,2,144,1]
private def L70:=p [21,1,37,1,53,1,141,2,142,2,144,1]
private def L71:=p [37,1,65,1,141,2,142,2,144,1,146,1]
private def L72:=p [12,12,17,612,141,612,142,612]
private def L73:=p [17,11,37,9,65,4,141,18,142,4]
private def L74:=p [21,9,141,13,142,13,143,8]
private def L75:=p [141,2,142,13,146,13]
private def L76:=p [142,2,143,13]
private def L77:=p [19,4,21,9,65,10,141,19,142,5]
private def L78:=p [37,24,141,24]
private def L79:=p [37,23,53,1]
private def L80:=p [37,12,53,12,65,12,141,36,142,12]
private def L81:=p [37,24,53,24,65,24,141,48,142,48]
private def L82:=p [6,4,37,12,53,12,65,12,141,28,142,28]
private def L83:=p [6,8,141,8,142,8]
private def L84:=p [14,8]
private def L85:=p [3,48,6,64,17,72,19,72,21,72,75,48,141,304,142,664]
private def L86:=p [3,6,6,2,80,6,141,8,142,32]
private def L87:=p [3,6,77,6,80,6,142,12]
private def L88:=p [6,1,17,3,19,3,21,3,47,3,63,3,75,3,77,3,81,8,141,11,145,4]
private def L89:=p [37,1,65,1,141,1,144,1,146,1]
private def L90:=p [141,1,143,1,147,1]
private def L91:=p [37,2,53,2,77,2,81,2,141,6,144,6,146,6]
private def L92:=p [17,19,84,3,141,19]
private def L93:=p [3,81,6,48,14,11,17,284]
private def L94:=p [146,20]
private def L95:=p [3,70,6,80,19,410,143,230]
private def L96:=p [3,4,6,1,146,65]
private def L97:=p [19,12,53,4,141,8,143,16]
private def L98:=p [6,4,19,42,45,78,53,92]
private def L99:=p [3,45,17,33,19,33,146,468]
private def L100:=p [3,180,13,20,14,52,17,324,19,324,21,324]
private def L101:=p [3,980,12,700,146,19740]
private def L102:=p [141,3,146,21]
private def L103:=p [17,15,19,15,21,15,141,3,143,9]
private def L104:=p [141,42,143,54]
private def L105:=p [3,980,12,700,143,19740]
private def L106:=p [6,7,21,31,65,56,69,95,140,6]
private def L107:=p [37,30,65,30,141,60]
private def L108:=p [37,30,53,30,65,30,141,60]
private def L109:=p [6,10,37,10,53,10,65,10,141,20]
private def L110:=p [6,30,13,1,14,5,84,12]
private def L111:=p [14,20]
private def L112:=p [141,60,146,60]
private def L113:=p [3,15,63,5,77,15,141,10]
private def L114:=p [3,17,6,3]
private def L115:=p [37,1,53,1,141,1,144,1,146,1]
private def L116:=p [17,4,19,4,141,8]
private def L117:=p [3,3,14,1,17,4]
private def L118:=p [19,8,141,8]
private def L119:=p [37,8,57,4,61,4]
private def L120:=p [146,8]
private def L121:=p [3,28,6,32,21,164,143,92]
private def L122:=p [3,12,6,4,146,200]
private def L123:=p [21,288,65,96,141,192,143,384]
private def L124:=p [21,8,65,8]
private def L125:=p [37,12,53,12,141,24]
private def L126:=p [37,12,53,12,65,12,141,24]
private def L127:=p [6,360,14,72,84,144]
private def L128:=p [141,24,146,24]
private def L129:=p [3,6,63,1,77,6,141,2]
private def L130:=p [3,13,6,3]
private def L131:=p [3,7,145,5]
private def L132:=p [53,1,65,1,141,1,144,1,146,1]
private def L133:=p [37,2,65,2,77,2,81,2,141,6,144,6,146,6]
private def L134:=p [84,3,146,7]
private def L135:=p [6,68,13,14,14,14,17,330,19,156,21,156]
private def L136:=p [14,1,146,7]
private def L137:=p [17,144,19,180,21,180,37,228,141,276,143,12]
private def L138:=p [3,54,13,25,14,41,17,30,21,21,29,69]
private def L139:=p [3,21,17,33,73,33,146,144]
private def L140:=p [3,1080,14,360,17,180,143,1800]
private def L141:=p [12,36,146,396]
private def L142:=p [141,3,146,9]
private def L143:=p [19,18,21,18,29,72,41,18,143,198]
private def L144:=p [141,18,143,30]
private def L145:=p [141,3,143,9]
private def L146:=p [57,6,61,3,65,11,141,10]
private def L147:=p [21,8,141,8]
private def L148:=p [3,9,6,3,21,100,140,158]
private def L149:=p [53,11,65,13,141,24]
private def L150:=p [37,2,53,12,65,12,141,4]
private def L151:=p [6,36,13,12,53,38,65,130]
private def L152:=p [6,72,14,24,65,24]
private def L153:=p [3,48,17,24,19,24,21,24,63,24,75,24,77,48,81,48,141,72]
private def L154:=p [17,4,19,4,21,4,77,4,81,4,141,6,145,3]
private def L155:=p [17,2,141,2]
private def L156:=p [3,9,14,3,17,12]
private def L157:=p [17,1,21,1,141,2]
private def L158:=p [3,9,14,3,21,12]
private def L159:=p [21,2,141,2]
private def L160:=p [84,6]
private def L161:=p [37,2,53,2,65,2]
private def L162:=p [6,1,13,1,14,1,37,1,53,1,65,1]
private def L163:=p [6,8,14,4]
private def L164:=p [14,2]
private def L165:=p [141,6,146,6]
private def L166:=p [3,36,17,72,19,72,21,72,77,180,80,36]
private def L167:=p [3,2]
private def L168:=p [3,1,6,1,14,1]
private def L169:=p [3,2,14,1]
private def L170:=p [6,1,14,8,53,9]
private def L171:=p [3,1,14,2]
private def L172:=p [13,3,14,7,65,27,84,9]
private def L173:=p [3,1,13,1,14,2]
private def L174:=p [37,2,83,13,84,9,141,15]
private def L175:=p [37,15,53,21,65,15,141,6]
private def L176:=p [6,2590,13,3430,14,1330,37,3570,53,1050,65,3570]
private def L177:=p [3,1,6,2,13,3,14,2]
private def L178:=p [47,24,77,24,141,24]
private def L179:=p [14,288,47,576,77,576,81,864,141,576]
private def L180:=p [6,4,14,8,81,12]
private def L181:=p [13,36,53,72,141,72]
private def L182:=p [13,1]
private def L183:=p [14,1,141,2]
private def L184:=p [14,1]
private def L185:=p [13,1,65,3,141,2]
private def L186:=p [6,1,13,2,65,3]
private def L187:=p [6,1,13,1]
private def L188:=p [63,6,77,6,141,6]
private def L189:=p [63,6,77,6]
private def L190:=p [6,1,14,2,77,3]
private def L191:=p [79,6,81,3]
private def L192:=p [3,1,6,1,13,4]
private def L193:=p [3,1,13,2]
private def L194:=p [14,4]
private def L195:=p [47,12,77,9]
private def L196:=p [6,2,14,4,77,3]
private def L197:=p [3,3,14,1]
private def u0_sz:ℕ→ℕ | 0=>3 | 1=>3 | 2=>3 | 3=>2 | 4=>1 | 5=>1 | _=>0
private def u0_ws:ℕ→ℕ | 0=>9 | 1=>9 | 2=>9 | 3=>8 | 4=>3 | 5=>3 | _=>0
private def u0_b0_r:List K6TRow:=[⟨0,0,0,4,0,0,true,31,3,0,3,0,3,0,3,0,3,24,3,1,2,24,4,2,2,24,9,3,6,24⟩,⟨1,0,0,3,2,0,false,29,5,0,2,0,2,17,0,0,0,0,2,0,2,7,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,17,2,0,2,7,0,0,0,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,16,0,false,15,3,0,2,0,2,17,2,0,2,7,2,1,1,24,3,2,1,24,0,0,0,0⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,7,2,0,2,17,3,1,2,24,7,2,5,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,4,0,0,0,0,1,0,1,4,2,0,2,16,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,4,1,0,1,4,0,0,0,0,2,0,2,16,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,4,1,0,1,4,2,0,2,16,0,0,0,0⟩,⟨1,0,1,4,0,0,false,31,3,0,2,0,2,17,2,0,2,7,2,1,1,24,3,2,1,24,7,3,4,24⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,4,0,0,0,0,1,0,1,4,2,1,1,16,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,4,1,0,1,4,0,0,0,0,2,1,1,16,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,7,1,0,1,7,1,0,1,10,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,4,1,0,1,4,2,1,1,16,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,12,1,0,1,12,1,0,1,0,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,23,0,0,1,0,1,3,1,0,1,2,1,0,1,0,0,0,0,0,4,0,4,19⟩]
private def u0_b0_t:ℕ→ℕ→ℕ→Bool→ℕ | 0,0,0,true=>0 | 2,0,0,false=>1 | 4,0,0,false=>2 | 16,0,0,false=>3 | 1,0,0,false=>4 | 6,0,0,false=>5 | 18,0,0,false=>6 | 20,0,0,false=>7 | 3,0,0,false=>8 | 5,0,0,false=>9 | 17,0,0,false=>10 | 0,1,0,false=>11 | 2,1,0,false=>12 | 4,1,0,false=>13 | 16,1,0,false=>14 | 1,1,0,false=>15 | 8,0,1,false=>16 | 8,0,2,false=>16 | 8,1,1,false=>17 | 8,1,2,false=>17 | _,_,_,_=>0
private def u0_b0_h:ℕ→List (ℕ×ℕ) | 0=>L0 | 1=>L0 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L4 | _=>[]
private def u0_b0_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,7,2=>L5 | 0,7,3=>L5 | 0,8,2=>L5 | 1,7,2=>L6 | 1,7,3=>L6 | 1,8,2=>L6 | 3,7,3=>L7 | 3,7,5=>L8 | 3,8,5=>L8 | _,_,_=>[]
private def u0_b0_c:ℕ→ℕ→FastCap | 0,1=>Fb (fun | 7,4=>(2,3,L9) | 8,3=>(1,0,L10) | 8,4=>(1,2,L11) | 9,2=>(1,0,L12) | 9,3=>(1,0,L10) | 9,4=>(1,2,L13) | 10,2=>(1,0,L12) | 10,3=>(1,0,L14) | 11,2=>(1,0,L15) | _,_=>(0,0,[])) | 0,2=>Fu 1 L16 | 1,1=>Fb (fun | 7,4=>(2,3,L9) | 8,3=>(1,0,L10) | 8,4=>(1,2,L11) | 9,2=>(1,0,L12) | 9,3=>(1,0,L10) | 9,4=>(1,2,L13) | 10,2=>(1,0,L12) | 10,3=>(1,0,L14) | 11,2=>(1,0,L15) | _,_=>(0,0,[])) | 1,2=>Fu 4 L17 | 2,1=>Fu 1 L18 | 2,2=>Fu 1 L19 | 3,1=>Fu 1 L20 | 3,2=>Fb (fun | 7,4=>(2,3,L21) | 8,3=>(1,2,L22) | 8,4=>(1,2,L23) | 9,3=>(1,0,L24) | 9,4=>(1,0,L25) | 10,3=>(1,0,L24) | _,_=>(0,0,[])) | 3,3=>Fu 1 L26 | 3,4=>Fu 60 L27 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 6 L28 | 4,5=>Fu 1 L29 | 4,6=>Fu 1 L30 | 4,7=>Fu 1 L31 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b0_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 0 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b0_sig:checkK6SigTableFast u0_b0_r 3 3 1 0 0 false u0_sz u0_ws u0_b0_vs u0_b0_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b0_fl:checkFlowTable 5 u0_b0_r.length 24 (fun i=>(u0_b0_r.getD i k6Dflt).nd) (fun i c=>(u0_b0_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b0_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b0_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b0_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b0_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b0_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b0_cap:checkAllCapFastK6 u0_b0_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) u0_b0_h u0_b0_i u0_b0_c=true:=by rfl
private def u0_b1_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,19,0,0,0,0,2,0,2,5,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,20,2,0,2,4,0,0,0,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,16,0,false,15,3,0,2,0,2,20,2,0,2,4,2,1,1,24,3,2,1,24,0,0,0,0⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,15,2,0,2,9,3,1,2,24,7,2,5,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,0,1,0,1,0,0,0,0,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨1,0,1,4,0,0,false,31,3,0,2,0,2,20,2,0,2,4,2,1,1,24,3,2,1,24,7,3,4,24⟩,⟨1,0,1,3,0,0,true,31,7,0,2,0,2,17,2,0,2,4,2,0,2,3,3,1,2,24,7,2,5,24⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,0,0,0,0,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,0,1,0,1,0,0,0,0,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,19,1,0,1,1,1,0,1,4,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,12,1,0,1,4,1,0,1,8,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,22,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,4,0,4,24⟩]
private def u0_b1_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 16,0,0,false=>2 | 1,0,0,false=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 0,1,0,false=>10 | 0,1,0,true=>11 | 2,1,0,false=>12 | 4,1,0,false=>13 | 16,1,0,false=>14 | 1,1,0,false=>15 | 8,0,1,false=>16 | 8,0,2,false=>16 | 8,1,1,false=>17 | 8,1,2,false=>17 | _,_,_,_=>0
private def u0_b1_c:ℕ→ℕ→FastCap | 0,1=>Fu 1 L33 | 0,2=>Fu 1 L34 | 1,1=>Fu 1 L35 | 1,2=>Fu 6 L36 | 2,1=>Fu 1 L37 | 2,2=>Fu 1 L38 | 3,1=>Fu 1 L39 | 3,2=>Fu 1 L40 | 3,3=>Fu 1 L41 | 3,4=>Fu 60 L42 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L43 | 4,5=>Fu 1 L44 | 4,6=>Fu 13 L45 | 4,7=>Fu 1 L46 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b1_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 1 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b1_sig:checkK6SigTableFast u0_b1_r 3 3 2 0 0 true u0_sz u0_ws u0_b1_vs u0_b1_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b1_fl:checkFlowTable 5 u0_b1_r.length 24 (fun i=>(u0_b1_r.getD i k6Dflt).nd) (fun i c=>(u0_b1_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b1_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b1_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b1_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b1_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b1_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b1_cap:checkAllCapFastK6 u0_b1_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true true 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true true) (fun _=>[]) (fun _ _ _=>[]) u0_b1_c=true:=by rfl
private def u0_b2_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,4,0,0,0,0,2,0,2,20,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,4,2,0,2,20,0,0,0,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,16,0,false,15,3,0,2,0,2,4,2,0,2,20,2,1,1,24,3,2,1,24,0,0,0,0⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,20,2,0,2,4,3,1,2,24,7,2,5,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,0,1,0,1,0,0,0,0,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨1,0,1,4,0,0,false,31,3,0,2,0,2,4,2,0,2,20,2,1,1,24,3,2,1,24,7,3,4,24⟩,⟨1,0,1,3,0,0,true,31,7,0,2,0,2,4,2,0,2,17,2,0,2,3,3,1,2,24,7,2,5,24⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,0,0,0,0,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,0,1,0,1,0,0,0,0,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,4,1,0,1,16,1,0,1,4,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,4,1,0,1,12,1,0,1,8,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,21,0,0,1,0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,4,0,4,24⟩]
private def u0_b2_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 16,0,0,false=>2 | 1,0,0,false=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 0,1,0,false=>10 | 0,1,0,true=>11 | 2,1,0,false=>12 | 4,1,0,false=>13 | 16,1,0,false=>14 | 1,1,0,false=>15 | 8,0,1,false=>16 | 8,0,2,false=>16 | 8,1,1,false=>17 | 8,1,2,false=>17 | _,_,_,_=>0
private def u0_b2_c:ℕ→ℕ→FastCap | 0,1=>Fu 4 L47 | 0,2=>Fu 2 L48 | 1,1=>Fu 1 L49 | 1,2=>Fu 1 L50 | 2,1=>Fu 1 L51 | 2,2=>Fu 1 L52 | 3,1=>Fu 1 L39 | 3,2=>Fu 1 L53 | 3,3=>Fu 1 L41 | 3,4=>Fu 60 L42 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L43 | 4,5=>Fu 1 L44 | 4,6=>Fu 13 L45 | 4,7=>Fu 1 L46 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b2_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 1 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b2_sig:checkK6SigTableFast u0_b2_r 3 3 2 0 1 true u0_sz u0_ws u0_b2_vs u0_b2_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b2_fl:checkFlowTable 5 u0_b2_r.length 24 (fun i=>(u0_b2_r.getD i k6Dflt).nd) (fun i c=>(u0_b2_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b2_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b2_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b2_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b2_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b2_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b2_cap:checkAllCapFastK6 u0_b2_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true true 1) (k6BN 13 3 3 3 0 u0_sz u0_ws false true true) (fun _=>[]) (fun _ _ _=>[]) u0_b2_c=true:=by rfl
private def u0_b3_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,2,0,0,0,0,2,0,2,10,3,1,2,12,7,2,5,12⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,9,2,0,2,3,0,0,0,0,3,1,2,12,7,2,5,12⟩,⟨1,0,0,3,16,0,false,15,3,0,2,0,2,9,2,0,2,3,2,1,1,12,3,2,1,12,0,0,0,0⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,3,2,0,2,9,3,1,2,12,7,2,5,12⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,12⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,12,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,0,1,0,1,0,0,0,0,0,2,0,2,12,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,12⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,12⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,12,0,0,0,0⟩,⟨1,0,1,4,0,0,false,31,3,0,2,0,2,9,2,0,2,3,2,1,1,12,3,2,1,12,7,3,4,12⟩,⟨1,0,1,3,0,0,true,31,7,0,2,0,2,3,2,0,2,3,2,0,2,6,3,1,2,12,7,2,5,12⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,0,0,0,0,0,1,0,1,0,2,1,1,12,5,1,4,12⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,0,1,0,1,0,0,0,0,0,2,1,1,12,5,1,4,12⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,1,1,0,1,0,1,0,1,11,2,1,1,12,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,0,1,0,1,0,2,1,1,12,5,1,4,12⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,3,1,0,1,3,1,0,1,6,0,0,0,0,6,1,5,12⟩,⟨2,1,1,1,8,1,false,19,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,4,0,4,12⟩]
private def u0_b3_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 16,0,0,false=>2 | 1,0,0,false=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 0,1,0,false=>10 | 0,1,0,true=>11 | 2,1,0,false=>12 | 4,1,0,false=>13 | 16,1,0,false=>14 | 1,1,0,false=>15 | 8,0,1,false=>16 | 8,0,2,false=>16 | 8,1,1,false=>17 | 8,1,2,false=>17 | _,_,_,_=>0
private def u0_b3_c:ℕ→ℕ→FastCap | 0,1=>Fu 2 L54 | 0,2=>Fu 1 L55 | 1,1=>Fu 60 L56 | 1,2=>Fu 1 L35 | 2,1=>Fu 1 L57 | 2,2=>Fu 1 L58 | 3,1=>Fu 1 L59 | 3,2=>Fu 1 L60 | 3,3=>Fu 1 L61 | 3,4=>Fu 60 L62 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L63 | 4,5=>Fu 1 L64 | 4,6=>Fu 13 L65 | 4,7=>Fu 1 L66 | 4,8=>Fu 1 L67 | _,_=>Fu 0 []
private def u0_b3_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 1 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b3_sig:checkK6SigTableFast u0_b3_r 3 3 2 0 2 true u0_sz u0_ws u0_b3_vs u0_b3_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b3_fl:checkFlowTable 5 u0_b3_r.length 12 (fun i=>(u0_b3_r.getD i k6Dflt).nd) (fun i c=>(u0_b3_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b3_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b3_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b3_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b3_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b3_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b3_cap:checkAllCapFastK6 u0_b3_r 143 13 2 12 u0_ws (k6AN 3 3 u0_sz u0_ws false true true 2) (k6BN 13 3 3 3 0 u0_sz u0_ws false true true) (fun _=>[]) (fun _ _ _=>[]) u0_b3_c=true:=by rfl
private def u0_b4_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,24,0,0,0,0,2,0,2,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,20,2,0,2,4,0,0,0,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,16,0,false,15,3,0,2,0,2,6,2,0,2,18,2,1,1,24,3,2,1,24,0,0,0,0⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,23,2,0,2,1,3,1,2,24,7,2,5,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,24,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,0,1,0,1,0,0,0,0,0,2,0,2,24,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,24,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,24,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,24,0,0,0,0⟩,⟨1,0,1,4,0,0,false,31,3,0,2,0,2,6,2,0,2,18,2,1,1,24,3,2,1,24,7,3,4,24⟩,⟨1,0,1,3,0,0,true,31,7,0,2,0,2,6,2,0,2,4,2,0,2,14,3,1,2,24,7,2,5,24⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,0,0,0,0,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,0,1,0,1,0,0,0,0,0,2,1,1,24,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,7,1,0,1,9,1,0,1,8,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,0,1,0,1,0,2,1,1,24,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,11,1,0,1,13,1,0,1,0,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,23,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,4,0,4,24⟩]
private def u0_b4_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 16,0,0,false=>2 | 1,0,0,false=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 0,1,0,false=>10 | 0,1,0,true=>11 | 2,1,0,false=>12 | 4,1,0,false=>13 | 16,1,0,false=>14 | 1,1,0,false=>15 | 8,0,1,false=>16 | 8,0,2,false=>16 | 8,1,1,false=>17 | 8,1,2,false=>17 | _,_,_,_=>0
private def u0_b4_h:ℕ→List (ℕ×ℕ) | 0=>L0 | 1=>L0 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L68 | 7=>L69 | 8=>L70 | _=>[]
private def u0_b4_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,9,2=>L71 | 1,9,3=>L71 | 1,10,2=>L71 | _,_,_=>[]
private def u0_b4_c:ℕ→ℕ→FastCap | 0,1=>Fu 60 L72 | 0,2=>Fu 1 L73 | 1,1=>Fb (fun | 9,4=>(1,1,L74) | 10,3=>(1,0,L75) | 11,2=>(1,0,L76) | _,_=>(0,0,[])) | 1,2=>Fu 1 L77 | 2,1=>Fu 1 L78 | 2,2=>Fu 1 L79 | 3,1=>Fu 1 L80 | 3,2=>Fu 1 L81 | 3,3=>Fu 1 L82 | 3,4=>Fu 1 L83 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L84 | 4,5=>Fu 17 L85 | 4,6=>Fu 1 L86 | 4,7=>Fu 1 L87 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b4_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 1 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b4_sig:checkK6SigTableFast u0_b4_r 3 3 2 0 4 true u0_sz u0_ws u0_b4_vs u0_b4_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b4_fl:checkFlowTable 5 u0_b4_r.length 24 (fun i=>(u0_b4_r.getD i k6Dflt).nd) (fun i c=>(u0_b4_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b4_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b4_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b4_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b4_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b4_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b4_cap:checkAllCapFastK6 u0_b4_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true true 4) (k6BN 13 3 3 3 0 u0_sz u0_ws false true true) u0_b4_h u0_b4_i u0_b4_c=true:=by rfl
private def u0_b5_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,25,0,0,0,0,2,0,2,35,3,1,2,60,7,2,5,60⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,22,2,0,2,38,0,0,0,0,3,1,2,60,7,2,5,60⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,25,2,0,2,35,3,1,2,60,7,2,5,60⟩,⟨1,0,0,2,2,0,true,29,5,0,2,0,2,24,0,0,0,0,2,0,2,36,3,1,2,0,7,1,6,60⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,60⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,7,0,0,0,0,1,0,1,7,2,0,2,46,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,7,1,0,1,20,0,0,0,0,2,0,2,33,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,60⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,60⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,20,1,0,1,10,2,0,2,30,0,0,0,0⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,7,0,0,0,0,1,0,1,10,2,1,1,43,5,1,4,60⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,10,1,0,1,20,0,0,0,0,2,1,1,30,5,1,4,60⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,22,1,0,1,20,1,0,1,18,2,1,1,60,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,20,1,0,1,10,2,1,1,30,5,1,4,60⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,19,1,0,1,20,1,0,1,21,0,0,0,0,6,1,5,60⟩,⟨2,1,1,1,8,1,false,21,0,0,1,0,1,6,0,0,0,0,1,0,1,4,0,0,0,0,4,0,4,50⟩]
private def u0_b5_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 1,0,0,false=>2 | 2,0,0,true=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 2,1,0,false=>10 | 4,1,0,false=>11 | 16,1,0,false=>12 | 1,1,0,false=>13 | 8,0,1,false=>14 | 8,0,2,false=>14 | 8,1,1,false=>15 | 8,1,2,false=>15 | _,_,_,_=>0
private def u0_b5_h:ℕ→List (ℕ×ℕ) | 0=>L0 | 1=>L0 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L88 | _=>[]
private def u0_b5_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,7,2=>L89 | 1,9,4=>L90 | 1,10,3=>L90 | 1,11,2=>L90 | 2,7,2=>L91 | _,_,_=>[]
private def u0_b5_c:ℕ→ℕ→FastCap | 0,1=>Fu 1 L92 | 0,2=>Fu 32 L93 | 1,1=>Fb (fun | 7,3=>(1,0,L94) | 7,4=>(29,85,L95) | 8,2=>(4,0,L96) | 8,3=>(1,0,L94) | 8,4=>(1,2,L97) | 9,2=>(4,0,L96) | 9,3=>(1,0,L94) | 10,2=>(4,0,L96) | _,_=>(0,0,[])) | 1,2=>Fu 6 L98 | 2,1=>Fb (fun | 7,3=>(29,21,L99) | 7,4=>(60,108,L100) | 8,2=>(1260,0,L101) | 8,3=>(1,0,L102) | 8,4=>(2,3,L103) | 9,2=>(1260,0,L101) | 9,3=>(1,0,L102) | 9,4=>(2,3,L104) | 10,2=>(1260,0,L101) | 10,3=>(1,0,L102) | 11,2=>(1260,0,L105) | _,_=>(0,0,[])) | 2,2=>Fu 6 L106 | 3,1=>Fu 1 L107 | 3,2=>Fu 1 L108 | 3,3=>Fu 1 L109 | 3,4=>Fu 2 L110 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L111 | 4,5=>Fb (fun | 7,6=>(1,0,L112) | _,_=>(0,0,[])) | 4,6=>Fb (fun | _,_=>(0,0,[])) | 4,7=>Fu 1 L113 | 4,8=>Fu 1 L114 | _,_=>Fu 0 []
private def u0_b5_vs:ℕ→ℕ→ℕ→Bool→Bool:=(fun m5 sl b4 isS => k6ValidSigStd 3 3 2 u0_sz u0_ws m5 sl b4 isS && (if isS then Nat.beq m5 2 else !(Nat.beq b4 0 && Nat.beq sl 0 && Nat.beq m5 16)))
set_option maxHeartbeats 2000000 in
private lemma u0_b5_sig:checkK6SigTableFast u0_b5_r 3 3 3 1 0 false u0_sz u0_ws u0_b5_vs u0_b5_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b5_fl:checkFlowTable 5 u0_b5_r.length 60 (fun i=>(u0_b5_r.getD i k6Dflt).nd) (fun i c=>(u0_b5_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b5_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b5_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b5_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b5_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b5_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b5_cap:checkAllCapFastK6 u0_b5_r 143 13 2 60 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) u0_b5_h u0_b5_i u0_b5_c=true:=by rfl
private def u0_b6_r:List K6TRow:=[⟨1,0,0,3,2,0,false,29,5,0,2,0,2,8,0,0,0,0,2,0,2,16,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,4,0,false,27,3,0,2,0,2,8,2,0,2,16,0,0,0,0,3,1,2,24,7,2,5,24⟩,⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,8,2,0,2,16,3,1,2,24,7,2,5,24⟩,⟨1,0,0,2,4,0,true,27,3,0,2,0,2,8,2,0,2,16,0,0,0,0,3,1,2,0,7,1,6,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,3,0,0,0,0,1,0,1,8,2,0,2,13,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,3,1,0,1,4,0,0,0,0,2,0,2,17,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,4,1,0,1,8,2,0,2,12,0,0,0,0⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,4,0,0,0,0,1,0,1,8,2,1,1,12,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,3,1,0,1,4,0,0,0,0,2,1,1,17,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,8,1,0,1,8,1,0,1,8,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,4,1,0,1,8,2,1,1,12,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,8,1,0,1,8,1,0,1,8,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,19,0,0,1,0,1,3,1,0,1,2,0,0,0,0,0,0,0,0,4,0,4,19⟩]
private def u0_b6_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 1,0,0,false=>2 | 4,0,0,true=>3 | 6,0,0,false=>4 | 18,0,0,false=>5 | 20,0,0,false=>6 | 3,0,0,false=>7 | 5,0,0,false=>8 | 17,0,0,false=>9 | 2,1,0,false=>10 | 4,1,0,false=>11 | 16,1,0,false=>12 | 1,1,0,false=>13 | 8,0,1,false=>14 | 8,0,2,false=>14 | 8,1,1,false=>15 | 8,1,2,false=>15 | _,_,_,_=>0
private def u0_b6_h:ℕ→List (ℕ×ℕ) | 0=>L0 | 1=>L0 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L88 | _=>[]
private def u0_b6_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 2,7,2=>L115 | 2,9,4=>L90 | 2,10,3=>L90 | 2,11,2=>L90 | _,_,_=>[]
private def u0_b6_c:ℕ→ℕ→FastCap | 0,1=>Fu 1 L116 | 0,2=>Fu 2 L117 | 1,1=>Fu 1 L118 | 1,2=>Fu 1 L119 | 2,1=>Fb (fun | 7,3=>(1,0,L120) | 7,4=>(29,34,L121) | 8,2=>(31,0,L122) | 8,3=>(1,0,L120) | 8,4=>(60,48,L123) | 9,2=>(31,0,L122) | 9,3=>(1,0,L120) | 10,2=>(31,0,L122) | _,_=>(0,0,[])) | 2,2=>Fu 1 L124 | 3,1=>Fu 1 L125 | 3,2=>Fu 1 L126 | 3,3=>Fu 1 L26 | 3,4=>Fu 60 L127 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L84 | 4,5=>Fb (fun | 7,6=>(1,0,L128) | _,_=>(0,0,[])) | 4,6=>Fb (fun | _,_=>(0,0,[])) | 4,7=>Fu 1 L129 | 4,8=>Fu 2 L130 | _,_=>Fu 0 []
private def u0_b6_vs:ℕ→ℕ→ℕ→Bool→Bool:=(fun m5 sl b4 isS => k6ValidSigStd 3 3 2 u0_sz u0_ws m5 sl b4 isS && (if isS then Nat.beq m5 4 else !(Nat.beq b4 0 && Nat.beq sl 0 && Nat.beq m5 16)))
set_option maxHeartbeats 2000000 in
private lemma u0_b6_sig:checkK6SigTableFast u0_b6_r 3 3 3 2 0 false u0_sz u0_ws u0_b6_vs u0_b6_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b6_fl:checkFlowTable 5 u0_b6_r.length 24 (fun i=>(u0_b6_r.getD i k6Dflt).nd) (fun i c=>(u0_b6_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b6_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b6_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b6_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b6_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b6_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b6_cap:checkAllCapFastK6 u0_b6_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) u0_b6_h u0_b6_i u0_b6_c=true:=by rfl
private def u0_b7_r:List K6TRow:=[⟨1,0,0,3,1,0,false,30,6,0,0,0,0,0,2,0,2,20,2,0,2,4,3,1,2,24,7,2,5,24⟩,⟨1,0,0,2,1,0,true,30,6,0,0,0,0,0,2,0,2,6,2,0,2,18,3,1,2,0,7,1,6,24⟩,⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,6,0,0,0,0,1,0,1,4,2,0,2,14,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,7,1,0,1,3,0,0,0,0,2,0,2,14,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,3,1,0,1,4,2,0,2,17,0,0,0,0⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,7,0,0,0,0,1,0,1,4,2,1,1,13,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,7,1,0,1,6,0,0,0,0,2,1,1,11,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,10,1,0,1,6,1,0,1,8,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,3,1,0,1,4,2,1,1,17,5,1,4,24⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,7,1,0,1,9,1,0,1,8,0,0,0,0,6,1,5,24⟩,⟨2,1,1,1,8,1,false,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,24⟩]
private def u0_b7_t:ℕ→ℕ→ℕ→Bool→ℕ | 1,0,0,false=>0 | 1,0,0,true=>1 | 6,0,0,false=>2 | 18,0,0,false=>3 | 20,0,0,false=>4 | 3,0,0,false=>5 | 5,0,0,false=>6 | 17,0,0,false=>7 | 2,1,0,false=>8 | 4,1,0,false=>9 | 16,1,0,false=>10 | 1,1,0,false=>11 | 8,0,1,false=>12 | 8,0,2,false=>12 | 8,1,1,false=>13 | 8,1,2,false=>13 | _,_,_,_=>0
private def u0_b7_h:ℕ→List (ℕ×ℕ) | 0=>L131 | 1=>L131 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L88 | _=>[]
private def u0_b7_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,7,2=>L132 | 0,9,4=>L90 | 0,10,3=>L90 | 0,11,2=>L90 | 1,7,2=>L133 | _,_,_=>[]
private def u0_b7_c:ℕ→ℕ→FastCap | 0,1=>Fb (fun | 7,3=>(1,0,L134) | 7,4=>(66,45,L135) | 8,2=>(1,0,L136) | 8,3=>(1,0,L134) | 8,4=>(60,24,L137) | 9,2=>(1,0,L136) | 9,3=>(1,0,L134) | 10,2=>(1,0,L136) | _,_=>(0,0,[])) | 0,2=>Fu 48 L138 | 1,1=>Fb (fun | 7,3=>(26,12,L139) | 7,4=>(420,630,L140) | 8,2=>(60,0,L141) | 8,3=>(1,0,L142) | 8,4=>(24,27,L143) | 9,2=>(60,0,L141) | 9,3=>(1,0,L142) | 9,4=>(2,3,L144) | 10,2=>(60,0,L141) | 10,3=>(1,0,L145) | 11,2=>(60,0,L141) | _,_=>(0,0,[])) | 1,2=>Fu 1 L146 | 2,1=>Fu 1 L147 | 2,2=>Fu 17 L148 | 3,1=>Fu 1 L149 | 3,2=>Fu 1 L150 | 3,3=>Fu 13 L151 | 3,4=>Fu 13 L152 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L84 | 4,5=>Fb (fun | 7,6=>(1,0,L128) | _,_=>(0,0,[])) | 4,6=>Fb (fun | _,_=>(0,0,[])) | 4,7=>Fu 11 L153 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b7_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 3 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b7_sig:checkK6SigTableFast u0_b7_r 3 3 0 0 0 false u0_sz u0_ws u0_b7_vs u0_b7_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b7_fl:checkFlowTable 5 u0_b7_r.length 24 (fun i=>(u0_b7_r.getD i k6Dflt).nd) (fun i c=>(u0_b7_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b7_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b7_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b7_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b7_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b7_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b7_cap:checkAllCapFastK6 u0_b7_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) u0_b7_h u0_b7_i u0_b7_c=true:=by rfl
private def u0_b8_r:List K6TRow:=[⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,1,0,0,0,0,1,0,1,1,2,0,2,4,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,1,1,0,1,1,0,0,0,0,2,0,2,4,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,1,1,0,1,1,2,0,2,4,0,0,0,0⟩,⟨2,0,1,2,2,0,false,29,13,0,1,0,1,1,0,0,0,0,1,0,1,1,2,0,2,4,5,1,4,6⟩,⟨2,0,1,2,4,0,false,27,11,0,1,0,1,1,1,0,1,1,0,0,0,0,2,0,2,4,5,1,4,6⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,2,1,0,1,2,1,0,1,2,2,1,1,6,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,14,0,0,0,0,0,1,0,1,1,1,0,1,1,2,0,2,4,5,1,4,6⟩,⟨1,1,0,2,8,1,false,23,7,0,1,0,1,2,1,0,1,2,1,0,1,2,0,0,0,0,6,1,5,6⟩,⟨1,1,0,1,8,1,true,23,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,6,0,6,6⟩,⟨2,1,1,1,8,1,false,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,6⟩]
private def u0_b8_t:ℕ→ℕ→ℕ→Bool→ℕ | 6,0,0,false=>0 | 18,0,0,false=>1 | 20,0,0,false=>2 | 3,0,0,false=>3 | 5,0,0,false=>4 | 17,0,0,false=>5 | 2,1,0,false=>6 | 4,1,0,false=>7 | 16,1,0,false=>8 | 1,1,0,false=>9 | 8,0,1,false=>10 | 8,0,2,false=>10 | 8,0,1,true=>11 | 8,0,2,true=>11 | 8,1,1,false=>12 | 8,1,2,false=>12 | _,_,_,_=>0
private def u0_b8_h:ℕ→List (ℕ×ℕ) | 0=>L0 | 1=>L0 | 2=>L1 | 3=>L2 | 4=>L0 | 5=>L3 | 6=>L154 | _=>[]
private def u0_b8_c:ℕ→ℕ→FastCap | 0,1=>Fu 1 L155 | 0,2=>Fu 24 L156 | 1,1=>Fu 1 L157 | 1,2=>Fu 24 L158 | 2,1=>Fu 1 L159 | 2,2=>Fu 24 L158 | 3,1=>Fu 1 L160 | 3,2=>Fu 1 L161 | 3,3=>Fu 2 L162 | 3,4=>Fu 6 L163 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L164 | 4,5=>Fb (fun | 7,6=>(1,0,L165) | _,_=>(0,0,[])) | 4,6=>Fb (fun | _,_=>(0,0,[])) | 4,7=>Fu 60 L166 | 4,8=>Fu 1 L167 | _,_=>Fu 0 []
private def u0_b8_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 5 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b8_sig:checkK6SigTableFast u0_b8_r 3 3 0 0 0 false u0_sz u0_ws u0_b8_vs u0_b8_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b8_fl:checkFlowTable 5 u0_b8_r.length 6 (fun i=>(u0_b8_r.getD i k6Dflt).nd) (fun i c=>(u0_b8_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b8_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b8_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b8_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b8_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b8_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b8_cap:checkAllCapFastK6 u0_b8_r 143 13 2 6 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) u0_b8_h (fun _ _ _=>[]) u0_b8_c=true:=by rfl
private def u0_b9_r:List K6TRow:=[⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,3,0,0,0,0,1,0,1,6,2,0,2,15,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,3,1,0,1,3,0,0,0,0,2,0,2,18,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,3,1,0,1,3,2,0,2,18,0,0,0,0⟩,⟨2,0,1,2,2,0,false,29,5,0,1,0,1,4,0,0,0,0,1,0,1,5,2,1,1,15,5,1,4,24⟩,⟨2,0,1,2,4,0,false,27,3,0,1,0,1,3,1,0,1,9,0,0,0,0,2,1,1,12,5,1,4,24⟩,⟨2,0,1,2,16,0,false,15,7,0,1,0,1,4,1,0,1,9,1,0,1,11,2,1,1,24,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,3,1,0,1,8,2,1,1,13,5,1,4,24⟩,⟨2,0,1,1,2,0,true,29,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,24⟩,⟨2,0,1,1,4,0,true,27,0,0,1,0,1,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,24⟩,⟨2,0,1,1,16,0,true,15,0,0,1,0,1,3,1,0,1,3,1,0,1,6,2,0,2,12,0,0,0,0⟩,⟨2,1,1,1,8,1,false,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,24⟩]
private def u0_b9_t:ℕ→ℕ→ℕ→Bool→ℕ | 6,0,0,false=>0 | 18,0,0,false=>1 | 20,0,0,false=>2 | 3,0,0,false=>3 | 5,0,0,false=>4 | 17,0,0,false=>5 | 2,1,0,false=>6 | 4,1,0,false=>7 | 16,1,0,false=>8 | 1,1,0,false=>9 | 2,1,0,true=>10 | 4,1,0,true=>11 | 16,1,0,true=>12 | 8,1,1,false=>13 | 8,1,2,false=>13 | _,_,_,_=>0
private def u0_b9_c:ℕ→ℕ→FastCap | 0,1=>Fu 2 L168 | 0,2=>Fu 2 L169 | 1,1=>Fu 4 L170 | 1,2=>Fu 1 L171 | 2,1=>Fu 6 L172 | 2,2=>Fu 1 L173 | 3,1=>Fu 1 L174 | 3,2=>Fu 2 L175 | 3,3=>Fu 1260 L176 | 3,4=>Fu 1 L177 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L84 | 4,5=>Fu 1 L178 | 4,6=>Fu 60 L179 | 4,7=>Fu 1 L180 | 4,8=>Fu 1 L32 | _,_=>Fu 0 []
private def u0_b9_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 7 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b9_sig:checkK6SigTableFast u0_b9_r 3 3 0 0 0 false u0_sz u0_ws u0_b9_vs u0_b9_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b9_fl:checkFlowTable 5 u0_b9_r.length 24 (fun i=>(u0_b9_r.getD i k6Dflt).nd) (fun i c=>(u0_b9_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b9_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b9_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b9_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b9_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b9_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b9_cap:checkAllCapFastK6 u0_b9_r 143 13 2 24 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) (fun _=>[]) (fun _ _ _=>[]) u0_b9_c=true:=by rfl
private def u0_b10_r:List K6TRow:=[⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,0,0,0,0,0,1,0,1,0,2,0,2,6,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,3,1,0,1,0,0,0,0,0,2,0,2,3,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,0,5,0,5,6⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,6,0,0,0,0⟩,⟨2,0,1,2,1,0,false,30,6,0,0,0,0,0,1,0,1,0,1,0,1,3,2,1,1,3,5,1,4,6⟩,⟨2,0,1,1,1,0,true,30,0,0,0,0,0,0,1,0,1,0,1,0,1,0,2,0,2,0,5,0,5,6⟩,⟨2,1,1,1,8,1,false,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,6⟩]
private def u0_b10_t:ℕ→ℕ→ℕ→Bool→ℕ | 6,0,0,false=>0 | 18,0,0,false=>1 | 20,0,0,false=>2 | 3,0,0,false=>3 | 5,0,0,false=>4 | 17,0,0,false=>5 | 1,1,0,false=>6 | 1,1,0,true=>7 | 8,1,1,false=>8 | 8,1,2,false=>8 | _,_,_,_=>0
private def u0_b10_c:ℕ→ℕ→FastCap | 0,1=>Fu 60 L181 | 0,2=>Fu 1 L182 | 1,1=>Fu 1 [] | 1,2=>Fu 1 [] | 2,1=>Fu 1 L183 | 2,2=>Fu 1 L184 | 3,1=>Fu 1 L183 | 3,2=>Fu 1 L185 | 3,3=>Fu 2 L186 | 3,4=>Fu 1 L187 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L164 | 4,5=>Fu 1 L188 | 4,6=>Fu 1 L189 | 4,7=>Fu 1 L190 | 4,8=>Fu 1 L167 | _,_=>Fu 0 []
private def u0_b10_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 8 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b10_sig:checkK6SigTableFast u0_b10_r 3 3 0 0 0 false u0_sz u0_ws u0_b10_vs u0_b10_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b10_fl:checkFlowTable 5 u0_b10_r.length 6 (fun i=>(u0_b10_r.getD i k6Dflt).nd) (fun i c=>(u0_b10_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b10_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b10_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b10_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b10_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b10_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b10_cap:checkAllCapFastK6 u0_b10_r 143 13 2 6 u0_ws (k6AN 3 3 u0_sz u0_ws false true false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false true false) (fun _=>[]) (fun _ _ _=>[]) u0_b10_c=true:=by rfl
private def u0_b11_r:List K6TRow:=[⟨2,0,0,1,6,0,false,25,0,0,1,0,1,0,0,0,0,0,0,0,0,0,2,0,2,3,5,0,5,9⟩,⟨2,0,0,1,18,0,false,13,0,0,1,0,1,3,0,0,0,0,1,0,1,0,2,0,2,9,0,0,0,0⟩,⟨2,0,0,1,20,0,false,11,0,0,1,0,1,3,1,0,1,0,0,0,0,0,2,0,2,9,0,0,0,0⟩,⟨2,0,0,1,3,0,false,28,0,0,0,0,0,0,0,0,0,0,1,0,1,0,2,0,2,3,5,0,5,9⟩,⟨2,0,0,1,5,0,false,26,0,0,0,0,0,0,1,0,1,0,0,0,0,0,2,0,2,3,5,0,5,9⟩,⟨2,0,0,1,17,0,false,14,0,0,0,0,0,0,1,0,1,2,1,0,1,1,2,0,2,9,0,0,0,0⟩,⟨2,1,1,1,8,1,false,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12⟩]
private def u0_b11_t:ℕ→ℕ→ℕ→Bool→ℕ | 6,0,0,false=>0 | 18,0,0,false=>1 | 20,0,0,false=>2 | 3,0,0,false=>3 | 5,0,0,false=>4 | 17,0,0,false=>5 | 8,1,1,false=>6 | 8,1,2,false=>6 | _,_,_,_=>0
private def u0_b11_c:ℕ→ℕ→FastCap | 0,1=>Fu 1 L182 | 0,2=>Fu 1 L182 | 1,1=>Fu 1 L182 | 1,2=>Fu 1 L182 | 2,1=>Fu 2 L182 | 2,2=>Fu 2 L182 | 3,1=>Fu 1 [] | 3,2=>Fu 1 L191 | 3,3=>Fu 2 L192 | 3,4=>Fu 1 L193 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 [] | 4,4=>Fu 1 L194 | 4,5=>Fu 1 L195 | 4,6=>Fu 1 L196 | 4,7=>Fu 1 L197 | 4,8=>Fu 1 L197 | _,_=>Fu 0 []
private def u0_b11_vs:ℕ→ℕ→ℕ→Bool→Bool:=(k6ValidSigStd 3 3 9 u0_sz u0_ws)
set_option maxHeartbeats 2000000 in
private lemma u0_b11_sig:checkK6SigTableFast u0_b11_r 3 3 0 0 0 false u0_sz u0_ws u0_b11_vs u0_b11_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma u0_b11_fl:checkFlowTable 5 u0_b11_r.length 12 (fun i=>(u0_b11_r.getD i k6Dflt).nd) (fun i c=>(u0_b11_r.getD i k6Dflt).cAllow c) (fun i c=>(u0_b11_r.getD i k6Dflt).cPairG c) (fun i c=>(u0_b11_r.getD i k6Dflt).cAvf c) (fun i c=>(u0_b11_r.getD i k6Dflt).cPrev c) (fun i c=>(u0_b11_r.getD i k6Dflt).cSc c) (fun i c=>(u0_b11_r.getD i k6Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma u0_b11_cap:checkAllCapFastK6 u0_b11_r 143 13 2 12 u0_ws (k6AN 3 3 u0_sz u0_ws false false false 0) (k6BN 13 3 3 3 0 u0_sz u0_ws false false false) (fun _=>[]) (fun _ _ _=>[]) u0_b11_c=true:=by rfl

set_option maxHeartbeats 800000 in
private lemma u0_m01 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hW12 : 12 ≤ (L3.biUnion id).card)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset B13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v => k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty → ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (b₁ b₂ : B13) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hne12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4) (hrest3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hd3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj1 : ∀ c : Fin 6, 1 ≤ cSz6 c3 c)
    (hhit1 : ∀ (a b : Fin 6), a ≠ b → 2 ≤ cSz6 c3 a → ∀ A : ↑L3, c3 A = a → cWt6 c3 a < cWt6 c3 b + A.1.card → ∃ B : ↑L3, c3 B = b ∧ (A.1 ∩ B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6), a ≠ b → d ≠ a → d ≠ b → cSz6 c3 a = 1 → 2 ≤ cSz6 c3 d → ∀ A : ↑L3, c3 A = a → ∀ C : ↑L3, c3 C = d → C.1.card * (cWt6 c3 d - C.1.card) < A.1.card * cWt6 c3 b → ∃ B : ↑L3, c3 B = b ∧ (A.1 ∩ B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6), a ≠ b → cSz6 c3 a = 1 → 2 ≤ cSz6 c3 b → ∀ A : ↑L3, c3 A = a → A.1.card = 4 → ∀ C : ↑L3, c3 C = b → C.1.card = 3 → 3 < cWt6 c3 b → ∃ B : ↑L3, c3 B = b ∧ (A.1 ∩ B.1).Nonempty)
    (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6)
    (hL3c : L3.card = 13) (hsz6 : ∀ i : Fin 6, cSz6 c3 (c6 i) = u0_sz i.1) (hws6 : ∀ i : Fin 6, cWt6 c3 (c6 i) = u0_ws i.1)
    (hb₁c : ∃ h1 : b₁ ∈ L3, c3 ⟨b₁, h1⟩ = c6 ⟨3, by omega⟩)
    (hb₂c : ∃ h2 : b₂ ∈ L3, c3 ⟨b₂, h2⟩ = c6 ⟨k6R2 3, by unfold k6R2; simp only [Nat.beq_eq]; split_ifs <;> omega⟩)
    (hI : (b₁ ∩ b₂).card = 0) (hnoSP7 : ¬ ((¬ ∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 0) ∧ ∃ j : Fin 6, (j = 4 ∨ j = 5) ∧ (∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 1 ∧ ∃ B : ↑L3, c3 B = c6 j ∧ w ∈ B.1) ∧ ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6 j ∧ v ∈ B.1)) (u : Fin 13) (hu1 : (L3.filter fun b => u ∈ b).card = 1) (hub1 : u ∉ b₁) (hub2 : u ∉ b₂) (hu5 : u ∈ cS c3 (c6 5)) : False := by
  subst hL3_def; let L3 := L.filter fun b => 3 ≤ b.card
  refine k6_surj_std_cascade L rfl hsize hlin hcov hW12 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 hc3 c6 hc6_inj 3 3 u0_sz u0_ws hsz6 hws6 (by omega) (by omega) hb₁c hb₂c ?_
  intro m hm vstar Vact hVact_disj hnd_out hvalid hstar_card hAvf1 hAvf2 hbase_v
  change (L3.filter fun b => u ∈ b).card = 1 at hu1
  have huV : u ∈ Vact := by
    by_contra hnot; have hle := hnd_out u hnot; rw [if_pos hu5] at hle
    have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
    have hdeg := degI13 L hsize hlin hcov hb4 u
    have hd40 : ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbu; simp only [mem_filter] at hb
      by_cases h1 : b = b₁; exact hub1 (h1 ▸ hbu); by_cases h2 : b = b₂; exact hub2 (h2 ▸ hbu); have := hrest3 b hb.1 h1 h2; omega
    rw [hd40] at hdeg; change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * (L3.filter fun b => u ∈ b).card + 0 = 12 at hdeg; omega
  have hru : k6Rank (mask5Of fun c : Fin 5 => u ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (if u ∈ cS c3 (c6 5) then 1 else 0) (if u ∈ b₁ then 1 else if u ∈ b₂ then 2 else 0) = 1 := by
    have hbu := hbase_v u huV; rw [hu1, if_pos hu5] at hbu
    have hpop0 : pop5 (mask5Of fun c : Fin 5 => u ∈ cS c3 (c6 ⟨c.1, by omega⟩)) = 0 := by omega
    unfold k6Rank; rw [hpop0, if_pos hu5, if_neg hub1, if_neg hub2]; rfl
  have hm_le1 : m ≤ 1 := by
    have h1 := hvalid u huV; unfold k6ValidSigStd at h1; dsimp only at h1; rw [hru] at h1
    by_cases h9 : m < 9
    · rw [if_pos (Nat.blt_eq.mpr h9)] at h1
      by_cases hs : decide (vstar = some u) = true
      · rw [if_pos hs, Bool.and_eq_true, Nat.beq_eq] at h1; omega
      · rw [if_neg hs, Bool.and_eq_true, Bool.and_eq_true] at h1; have h1' := h1.2.1; by_cases h0 : m = 0; omega; rw [if_neg (fun h => h0 (Nat.beq_eq.mp h)), Nat.ble_eq] at h1'; omega
    · rw [if_neg (fun h => h9 (Nat.blt_eq.mp h)), Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1; omega
  have h01 : m = 0 ∨ m = 1 := by omega
  rcases h01 with rfl | rfl
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 1 0 0 (fun h => absurd h (by decide)) (fun _ => hAvf1 rfl) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b0_r 24 u0_b0_vs u0_b0_t u0_b0_h u0_b0_i u0_b0_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b0_sig u0_b0_fl u0_b0_cap
  · obtain ⟨v0, hv0V, hv0s⟩ := k6_vstar_extract Vact vstar (hstar_card (by decide))
    have hv0_d3 : (L3.filter fun b => v0 ∈ b).card = 1 ∧ v0 ∈ cS c3 (c6 5) := by
      obtain ⟨w, hw1, hw5⟩ := hAvf2 rfl
      have hvs := hvalid v0 hv0V; rw [decide_eq_true hv0s] at hvs
      unfold k6ValidSigStd at hvs; dsimp only at hvs; rw [if_pos (by decide : Nat.blt 1 9 = true), if_pos rfl, Bool.and_eq_true, Nat.beq_eq] at hvs
      have hrk := k6Rank_eq_1 _ _ _ hvs.2; have hbv := hbase_v v0 hv0V
      have hle1 : (if Nat.beq (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have hv05 : v0 ∈ cS c3 (c6 5) := by by_contra h; rw [if_neg h] at hrk; omega
      exact ⟨by rw [hbv.1]; omega, hv05⟩
    by_cases ho10 : ∃ u : Fin 13, (L3.filter fun b => u ∈ b).card = 1 ∧ u ∉ b₁ ∧ u ∉ b₂ ∧ u ∉ cS c3 (c6 5)
    · obtain ⟨u, hu1, hub1, hub2, hu5⟩ := ho10
      have huV : u ∈ Vact := by
        by_contra hnot; have hle := hnd_out u hnot; rw [if_neg hu5] at hle
        have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
        have hdeg := degI13 L hsize hlin hcov hb4 u
        have hd40 : ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbu; simp only [mem_filter] at hb
          by_cases h1 : b = b₁; exact hub1 (h1 ▸ hbu); by_cases h2 : b = b₂; exact hub2 (h2 ▸ hbu); have := hrest3 b hb.1 h1 h2; omega
        rw [hd40] at hdeg; change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * (L3.filter fun b => u ∈ b).card + 0 = 12 at hdeg; omega
      have hunv0 : vstar ≠ some u := fun h => hu5 (Option.some.inj (hv0s.symm.trans h) ▸ hv0_d3.2)
      have hd4u : ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbu; simp only [mem_filter] at hb
        by_cases h1 : b = b₁; exact hub1 (h1 ▸ hbu); by_cases h2 : b = b₂; exact hub2 (h2 ▸ hbu); have := hrest3 b hb.1 h1 h2; omega
      obtain ⟨cu, hcuS, _⟩ := k6_d3_1_mem_color c3 hc3 c6 hc6_inj u hu1 hu5
      fin_cases cu
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b1_r 24 u0_b1_vs u0_b1_t (fun _=>[]) (fun _ _ _=>[]) u0_b1_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b1_sig u0_b1_fl u0_b1_cap
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 1 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b2_r 24 u0_b2_vs u0_b2_t (fun _=>[]) (fun _ _ _=>[]) u0_b2_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b2_sig u0_b2_fl u0_b2_cap
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 2 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b3_r 12 u0_b3_vs u0_b3_t (fun _=>[]) (fun _ _ _=>[]) u0_b3_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b3_sig u0_b3_fl u0_b3_cap
      · exfalso; have hbv := hvalid u huV
        have hm := (testBit_mask5Of (fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩)) 3).mpr hcuS; dsimp at hm
        have hb0 : (if u ∈ b₁ then 1 else if u ∈ b₂ then 2 else 0) = 0 := by simp [hub1, hub2]
        have hsl0 : (if u ∈ cS c3 (c6 5) then 1 else 0) = 0 := if_neg hu5
        have hne : decide (vstar = some u) = false := decide_eq_false hunv0
        rw [hb0, hsl0, hne] at hbv; unfold k6ValidSigStd at hbv
        have hlt := mask5Of_lt (fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩))
        have himp := k6_all32_spec (fun m5 _ _ => !Nat.testBit m5 3 || !k6ValidBase 3 3 u0_sz u0_ws m5 0 0) rfl (mask5Of fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩)) hlt 0 (by decide) 0 (by decide)
        rw [hm, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at himp; rw [himp] at hbv; simp at hbv
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 4 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b4_r 24 u0_b4_vs u0_b4_t u0_b4_h u0_b4_i u0_b4_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b4_sig u0_b4_fl u0_b4_cap
    · push Not at ho10
      have hno0' : ¬ ∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 0 := fun ⟨w, hw0⟩ => by
        have hwV : w ∈ Vact := by
          by_contra hnot; have hle := hnd_out w hnot
          have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
          have hdeg := degI13 L hsize hlin hcov hb4 w
          have hd40 : ((L.filter fun b => b.card = 4).filter fun b => w ∈ b).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbw
            have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩, hbw⟩⟩; omega
          rw [hd40] at hdeg; change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * (L3.filter fun b => w ∈ b).card + 0 = 12 at hdeg; split_ifs at hle <;> omega
        have hvw := hvalid w hwV; unfold k6ValidSigStd at hvw; dsimp only at hvw; have hbw := hbase_v w hwV
        have hpop0 : pop5 (mask5Of fun c : Fin 5 => w ∈ cS c3 (c6 ⟨c.1, by omega⟩)) = 0 ∧ (if w ∈ cS c3 (c6 5) then 1 else 0) = 0 := by rw [hw0] at hbw; omega
        have hb40 : (if w ∈ b₁ then 1 else if w ∈ b₂ then 2 else 0) = 0 := by
          have hnb1 : w ∉ b₁ := fun h1 => by have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁c.1, h1⟩⟩; omega
          have hnb2 : w ∉ b₂ := fun h2 => by have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb₂c.1, h2⟩⟩; omega
          simp [hnb1, hnb2]
        have hr0 : k6Rank (mask5Of fun c : Fin 5 => w ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (if w ∈ cS c3 (c6 5) then 1 else 0) (if w ∈ b₁ then 1 else if w ∈ b₂ then 2 else 0) = 0 := by unfold k6Rank; rw [hpop0.1, hpop0.2, hb40]; rfl
        rw [if_pos (by decide : Nat.blt 1 9 = true)] at hvw
        by_cases hws : decide (vstar = some w) = true
        · rw [if_pos hws, hr0] at hvw; simp at hvw
        · rw [if_neg hws, hr0, if_neg (by decide : Nat.beq 1 0 = true → False)] at hvw; simp at hvw
      exact hnoSP7 ⟨hno0', 5, Or.inr rfl, ⟨v0, hv0_d3.1, by obtain ⟨B, hBc, hvB⟩ := mcS.mp hv0_d3.2; exact ⟨B, hBc, hvB⟩⟩, fun v hv1 hvb1 hvb2 => by obtain ⟨B, hBc, hvB⟩ := mcS.mp (ho10 v hv1 hvb1 hvb2); exact ⟨B, hBc, hvB⟩⟩

set_option maxHeartbeats 1200000 in
private lemma close_u0 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset B13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v => k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty → ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hW12 : 12 ≤ (L3.biUnion id).card) (hd3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (b₁ b₂ : B13) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hne12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4) (hrest3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑L3 → Fin 6) (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj_ex : ∀ c : Fin 6, ∃ B : ↑L3, c3 B = c)
    (hwsq : ∀ f : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c : Fin 6, ∃ B : ↑L3, f B = c) → ∑ c : Fin 6, cWt6 f c ^ 2 ≤ ∑ c : Fin 6, cWt6 c3 c ^ 2)
    (hcb1c : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 3) (hcb2c : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 3)
    (hsc0 : cSz6 c3 (c6 0) = 3) (hsc1 : cSz6 c3 (c6 1) = 3)
    (hsc2 : cSz6 c3 (c6 2) = 3) (hsc3 : cSz6 c3 (c6 3) = 2)
    (hsc4 : cSz6 c3 (c6 4) = 1) (hsc5 : cSz6 c3 (c6 5) = 1)
    (hnoSP7 : ¬ ((¬ ∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 0) ∧ ∃ j : Fin 6, (j = 4 ∨ j = 5) ∧ (∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 1 ∧ ∃ B : ↑L3, c3 B = c6 j ∧ w ∈ B.1) ∧ ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6 j ∧ v ∈ B.1)) : False := by
  subst hL3_def; let L3 := L.filter fun b => 3 ≤ b.card
  have hsz6 : ∀ i : Fin 6, cSz6 c3 (c6 i) = u0_sz i.1 := fun i => by fin_cases i <;> assumption
  obtain ⟨hsurj1, hL3c, hwc, hb₁c, hb₂c⟩ := k6_profile_setup rfl b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hsurj_ex 3 3 hcb1c hcb2c u0_sz hsz6
  have hws6 : ∀ i : Fin 6, cWt6 c3 (c6 i) = u0_ws i.1 := fun i => by rw [hwc i]; fin_cases i <;> decide
  have hpos : ∀ B ∈ L3, 1 ≤ B.card := fun B hB => by have := (mem_filter.mp hB).2; omega
  obtain ⟨hhit1, hhit2, hhit3⟩ := k6_hits_of_wsq_max hpos c3 hc3 hsurj1 hwsq
  have hI : (b₁ ∩ b₂).card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    by_contra hne; rw [Finset.not_disjoint_iff_nonempty_inter] at hne
    obtain ⟨h1, hc1⟩ := hb₁c; obtain ⟨h2, hc2⟩ := hb₂c
    exact hc3 ⟨b₁, h1⟩ ⟨b₂, h2⟩ (fun h => hne12 (congrArg Subtype.val h)) hne (hc1.trans hc2.symm)
  refine k6_surj_std_cascade L rfl hsize hlin hcov hW12 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 hc3 c6 hc6_inj 3 3 u0_sz u0_ws hsz6 hws6 (by omega) (by omega) hb₁c hb₂c ?_
  intro m hm vstar Vact hVact_disj hnd_out hvalid hstar_card hAvf1 hAvf2 hbase_v
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 1 0 0 (fun h => absurd h (by decide)) (fun _ => hAvf1 rfl) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b0_r 24 u0_b0_vs u0_b0_t u0_b0_h u0_b0_i u0_b0_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b0_sig u0_b0_fl u0_b0_cap
  · obtain ⟨v0, hv0V, hv0s⟩ := k6_vstar_extract Vact vstar (hstar_card (by decide))
    have hv0_d3 : (L3.filter fun b => v0 ∈ b).card = 1 ∧ v0 ∈ cS c3 (c6 5) := by
      obtain ⟨w, hw1, hw5⟩ := hAvf2 rfl
      have hvs := hvalid v0 hv0V; rw [decide_eq_true hv0s] at hvs
      unfold k6ValidSigStd at hvs; dsimp only at hvs; rw [if_pos (by decide : Nat.blt 1 9 = true), if_pos rfl, Bool.and_eq_true, Nat.beq_eq] at hvs
      have hrk := k6Rank_eq_1 _ _ _ hvs.2; have hbv := hbase_v v0 hv0V
      have hle1 : (if Nat.beq (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have hv05 : v0 ∈ cS c3 (c6 5) := by by_contra h; rw [if_neg h] at hrk; omega
      exact ⟨by rw [hbv.1]; omega, hv05⟩
    by_cases ho10 : ∃ u : Fin 13, (L3.filter fun b => u ∈ b).card = 1 ∧ u ∉ b₁ ∧ u ∉ b₂ ∧ u ∉ cS c3 (c6 5)
    · obtain ⟨u, hu1, hub1, hub2, hu5⟩ := ho10
      have huV : u ∈ Vact := by
        by_contra hnot; have hle := hnd_out u hnot; rw [if_neg hu5] at hle
        have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
        have hdeg := degI13 L hsize hlin hcov hb4 u
        have hd40 : ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbu; simp only [mem_filter] at hb
          by_cases h1 : b = b₁; exact hub1 (h1 ▸ hbu); by_cases h2 : b = b₂; exact hub2 (h2 ▸ hbu); have := hrest3 b hb.1 h1 h2; omega
        rw [hd40] at hdeg; change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * (L3.filter fun b => u ∈ b).card + 0 = 12 at hdeg; omega
      have hunv0 : vstar ≠ some u := fun h => hu5 (Option.some.inj (hv0s.symm.trans h) ▸ hv0_d3.2)
      have hd4u : ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbu; simp only [mem_filter] at hb
        by_cases h1 : b = b₁; exact hub1 (h1 ▸ hbu); by_cases h2 : b = b₂; exact hub2 (h2 ▸ hbu); have := hrest3 b hb.1 h1 h2; omega
      obtain ⟨cu, hcuS, _⟩ := k6_d3_1_mem_color c3 hc3 c6 hc6_inj u hu1 hu5
      fin_cases cu
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b1_r 24 u0_b1_vs u0_b1_t (fun _=>[]) (fun _ _ _=>[]) u0_b1_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b1_sig u0_b1_fl u0_b1_cap
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 1 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b2_r 24 u0_b2_vs u0_b2_t (fun _=>[]) (fun _ _ _=>[]) u0_b2_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b2_sig u0_b2_fl u0_b2_cap
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 2 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b3_r 12 u0_b3_vs u0_b3_t (fun _=>[]) (fun _ _ _=>[]) u0_b3_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b3_sig u0_b3_fl u0_b3_cap
      · exfalso; have hbv := hvalid u huV
        have hm := (testBit_mask5Of (fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩)) 3).mpr hcuS; dsimp at hm
        have hb0 : (if u ∈ b₁ then 1 else if u ∈ b₂ then 2 else 0) = 0 := by simp [hub1, hub2]
        have hsl0 : (if u ∈ cS c3 (c6 5) then 1 else 0) = 0 := if_neg hu5
        have hne : decide (vstar = some u) = false := decide_eq_false hunv0
        rw [hb0, hsl0, hne] at hbv; unfold k6ValidSigStd at hbv
        have hlt := mask5Of_lt (fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩))
        have himp := k6_all32_spec (fun m5 _ _ => !Nat.testBit m5 3 || !k6ValidBase 3 3 u0_sz u0_ws m5 0 0) rfl (mask5Of fun j : Fin 5 => u ∈ cS c3 (c6 ⟨j.1, by omega⟩)) hlt 0 (by decide) 0 (by decide)
        rw [hm, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at himp; rw [himp] at hbv; simp at hbv
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true true 2 0 4 (fun h => absurd h (by decide)) (fun h => by omega) (fun _ => hAvf2 rfl) (fun h => by omega) (fun _ => by omega) u0_b4_r 24 u0_b4_vs u0_b4_t u0_b4_h u0_b4_i u0_b4_c hvalid hstar_card (fun _ => card_pos.mpr ⟨u, mem_filter.mpr ⟨huV, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.beq_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨hunv0, hu1⟩, hd4u⟩, if_neg hu5⟩, hcuS⟩⟩⟩) u0_b4_sig u0_b4_fl u0_b4_cap
    · push Not at ho10
      have hno0' : ¬ ∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 0 := fun ⟨w, hw0⟩ => by
        have hwV : w ∈ Vact := by
          by_contra hnot; have hle := hnd_out w hnot
          have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
          have hdeg := degI13 L hsize hlin hcov hb4 w
          have hd40 : ((L.filter fun b => b.card = 4).filter fun b => w ∈ b).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro b hb hbw
            have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩, hbw⟩⟩; omega
          rw [hd40] at hdeg; change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * (L3.filter fun b => w ∈ b).card + 0 = 12 at hdeg; split_ifs at hle <;> omega
        have hvw := hvalid w hwV; unfold k6ValidSigStd at hvw; dsimp only at hvw; have hbw := hbase_v w hwV
        have hpop0 : pop5 (mask5Of fun c : Fin 5 => w ∈ cS c3 (c6 ⟨c.1, by omega⟩)) = 0 ∧ (if w ∈ cS c3 (c6 5) then 1 else 0) = 0 := by rw [hw0] at hbw; omega
        have hb40 : (if w ∈ b₁ then 1 else if w ∈ b₂ then 2 else 0) = 0 := by
          have hnb1 : w ∉ b₁ := fun h1 => by have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁c.1, h1⟩⟩; omega
          have hnb2 : w ∉ b₂ := fun h2 => by have : 0 < (L3.filter fun b => w ∈ b).card := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb₂c.1, h2⟩⟩; omega
          simp [hnb1, hnb2]
        have hr0 : k6Rank (mask5Of fun c : Fin 5 => w ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (if w ∈ cS c3 (c6 5) then 1 else 0) (if w ∈ b₁ then 1 else if w ∈ b₂ then 2 else 0) = 0 := by unfold k6Rank; rw [hpop0.1, hpop0.2, hb40]; rfl
        rw [if_pos (by decide : Nat.blt 1 9 = true)] at hvw
        by_cases hws : decide (vstar = some w) = true
        · rw [if_pos hws, hr0] at hvw; simp at hvw
        · rw [if_neg hws, hr0, if_neg (by decide : Nat.beq 1 0 = true → False)] at hvw; simp at hvw
      exact hnoSP7 ⟨hno0', 5, Or.inr rfl, ⟨v0, hv0_d3.1, by obtain ⟨B, hBc, hvB⟩ := mcS.mp hv0_d3.2; exact ⟨B, hBc, hvB⟩⟩, fun v hv1 hvb1 hvb2 => by obtain ⟨B, hBc, hvB⟩ := mcS.mp (ho10 v hv1 hvb1 hvb2); exact ⟨B, hBc, hvB⟩⟩
  · obtain ⟨v0, hv0V, hv0s⟩ := k6_vstar_extract Vact vstar (hstar_card (by decide))
    by_cases ho10_4 : ∃ u ∈ Vact, (L3.filter fun b => u ∈ b).card = 1 ∧ u ∉ b₁ ∧ u ∉ b₂ ∧ u ∈ cS c3 (c6 4)
    · obtain ⟨u, huV, hu1, hub1, hub2, huS4⟩ := ho10_4
      let c6' : Fin 6 → Fin 6 := fun i => if i = 4 then c6 5 else if i = 5 then c6 4 else c6 i
      have hc6'_inj : Function.Injective c6' := k6_swap_inj c6 hc6_inj 4 5
      have hsz6' : ∀ i : Fin 6, cSz6 c3 (c6' i) = u0_sz i.1 := fun i => by fin_cases i <;> simp [c6', hsz6, u0_sz]
      have hws6' : ∀ i : Fin 6, cWt6 c3 (c6' i) = u0_ws i.1 := fun i => by fin_cases i <;> simp [c6', hws6, u0_ws]
      have hb₁c' : ∃ h1 : b₁ ∈ L3, c3 ⟨b₁, h1⟩ = c6' 3 := by obtain ⟨h1, hc1⟩ := hb₁c; exact ⟨h1, by simp [c6', hc1]⟩
      have hb₂c' : ∃ h2 : b₂ ∈ L3, c3 ⟨b₂, h2⟩ = c6' 3 := by obtain ⟨h2, hc2⟩ := hb₂c; exact ⟨h2, by simp [c6', k6R2, hc2]⟩
      have hnoSP7' : ¬ ((¬ ∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 0) ∧ ∃ j : Fin 6, (j = 4 ∨ j = 5) ∧ (∃ w : Fin 13, (L3.filter fun b => w ∈ b).card = 1 ∧ ∃ B : ↑L3, c3 B = c6' j ∧ w ∈ B.1) ∧ ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card = 1 → v ∉ b₁ → v ∉ b₂ → ∃ B : ↑L3, c3 B = c6' j ∧ v ∈ B.1) := fun ⟨hno0, j, hj, hw, hall⟩ => by
        rcases hj with rfl | rfl
        · exact hnoSP7 ⟨hno0, 5, Or.inr rfl, (by obtain ⟨w, hw1, B, hBc, hwB⟩ := hw; exact ⟨w, hw1, B, by simpa [c6'] using hBc, hwB⟩), fun v hv1 hvb1 hvb2 => by obtain ⟨B, hBc, hvB⟩ := hall v hv1 hvb1 hvb2; exact ⟨B, by simpa [c6'] using hBc, hvB⟩⟩
        · exact hnoSP7 ⟨hno0, 4, Or.inl rfl, (by obtain ⟨w, hw1, B, hBc, hwB⟩ := hw; exact ⟨w, hw1, B, by simpa [c6'] using hBc, hwB⟩), fun v hv1 hvb1 hvb2 => by obtain ⟨B, hBc, hvB⟩ := hall v hv1 hvb1 hvb2; exact ⟨B, by simpa [c6'] using hBc, hvB⟩⟩
      exact u0_m01 L rfl hsize hlin hcov hW12 hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6' hc6'_inj hL3c hsz6' hws6' hb₁c' hb₂c' hI hnoSP7' u hu1 hub1 hub2 (by simp [c6', huS4])
    · push Not at ho10_4
      have hvs := hvalid v0 hv0V; rw [decide_eq_true hv0s] at hvs
      have h2c := k6_all32_spec (fun m5 sl b4 => !k6ValidSigStd 3 3 2 u0_sz u0_ws m5 sl b4 true || ((Nat.beq m5 2 || Nat.beq m5 4 || Nat.beq m5 16) && Nat.beq sl 0 && Nat.beq b4 0)) rfl (mask5Of fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (mask5Of_lt _) (if v0 ∈ cS c3 (c6 5) then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega)
      rw [hvs, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at h2c
      obtain ⟨⟨hm5, hsl⟩, hb4⟩ := h2c
      have hnb1 : v0 ∉ b₁ := by intro h; rw [if_pos h] at hb4; omega
      have hnb2 : v0 ∉ b₂ := by intro h; rw [if_neg hnb1, if_pos h] at hb4; omega
      have hbv := hbase_v v0 hv0V
      rcases hm5 with (h | h) | h
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 3 1 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun _ => ⟨by omega, v0, by rw [hbv.1, h, hsl]; decide, (testBit_mask5Of (fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) 1).mp (by rw [h]; decide)⟩) (fun _ => by omega) u0_b5_r 60 u0_b5_vs u0_b5_t u0_b5_h u0_b5_i u0_b5_c (fun v hv => by have h1 := hvalid v hv; unfold u0_b5_vs; simp only [Bool.and_eq_true]; refine ⟨h1, ?_⟩; exact dite (decide (vstar = some v) = true) (fun hs => by rw [if_pos hs, Nat.beq_eq]; exact (Option.some.inj (hv0s.symm.trans (of_decide_eq_true hs))) ▸ h) (fun hs => by rw [if_neg hs, Bool.not_eq_true', Bool.eq_false_iff]; intro hbad; simp only [Bool.and_eq_true, Nat.beq_eq] at hbad; rcases hbad with ⟨⟨hb40, hsl0⟩, hm⟩;   have hbv := hbase_v v hv; have hnb1 : v ∉ b₁ := (by intro h'; rw [if_pos h'] at hb40; omega); have hnb2 : v ∉ b₂ := (by intro h'; rw [if_neg hnb1, if_pos h'] at hb40; omega);   exact ho10_4 v hv (by rw [hbv.1, hm, hsl0]; decide) hnb1 hnb2 ((testBit_mask5Of (fun c : Fin 5 => v ∈ cS c3 (c6 ⟨c.1, by omega⟩)) 4).mp (by rw [hm]; decide)))) hstar_card (fun h => absurd h (by decide)) u0_b5_sig u0_b5_fl u0_b5_cap
      · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 3 2 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun _ => ⟨by omega, v0, by rw [hbv.1, h, hsl]; decide, (testBit_mask5Of (fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) 2).mp (by rw [h]; decide)⟩) (fun _ => by omega) u0_b6_r 24 u0_b6_vs u0_b6_t u0_b6_h u0_b6_i u0_b6_c (fun v hv => by have h1 := hvalid v hv; unfold u0_b6_vs; simp only [Bool.and_eq_true]; refine ⟨h1, ?_⟩; exact dite (decide (vstar = some v) = true) (fun hs => by rw [if_pos hs, Nat.beq_eq]; exact (Option.some.inj (hv0s.symm.trans (of_decide_eq_true hs))) ▸ h) (fun hs => by rw [if_neg hs, Bool.not_eq_true', Bool.eq_false_iff]; intro hbad; simp only [Bool.and_eq_true, Nat.beq_eq] at hbad; rcases hbad with ⟨⟨hb40, hsl0⟩, hm⟩;   have hbv := hbase_v v hv; have hnb1 : v ∉ b₁ := (by intro h'; rw [if_pos h'] at hb40; omega); have hnb2 : v ∉ b₂ := (by intro h'; rw [if_neg hnb1, if_pos h'] at hb40; omega);   exact ho10_4 v hv (by rw [hbv.1, hm, hsl0]; decide) hnb1 hnb2 ((testBit_mask5Of (fun c : Fin 5 => v ∈ cS c3 (c6 ⟨c.1, by omega⟩)) 4).mp (by rw [hm]; decide)))) hstar_card (fun h => absurd h (by decide)) u0_b6_sig u0_b6_fl u0_b6_cap
      · exact absurd ((testBit_mask5Of (fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) 4).mp (by rw [h]; decide)) (ho10_4 v0 hv0V (by rw [hbv.1, h, hsl]; decide) hnb1 hnb2)
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 0 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b7_r 24 u0_b7_vs u0_b7_t u0_b7_h u0_b7_i u0_b7_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b7_sig u0_b7_fl u0_b7_cap
  · obtain ⟨v0, hv0V, hv0s⟩ := k6_vstar_extract Vact vstar (hstar_card (by decide))
    have hvs := hvalid v0 hv0V; rw [decide_eq_true hv0s] at hvs
    have hnv := k6_all32_spec (fun m5 sl b4 => !k6ValidSigStd 3 3 4 u0_sz u0_ws m5 sl b4 true) rfl (mask5Of fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (mask5Of_lt _) (if v0 ∈ cS c3 (c6 5) then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega)
    rw [hvs] at hnv; exact absurd hnv (by decide)
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 0 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b8_r 6 u0_b8_vs u0_b8_t u0_b8_h (fun _ _ _=>[]) u0_b8_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b8_sig u0_b8_fl u0_b8_cap
  · obtain ⟨v0, hv0V, hv0s⟩ := k6_vstar_extract Vact vstar (hstar_card (by decide))
    have hvs := hvalid v0 hv0V; rw [decide_eq_true hv0s] at hvs
    have hnv := k6_all32_spec (fun m5 sl b4 => !k6ValidSigStd 3 3 6 u0_sz u0_ws m5 sl b4 true) rfl (mask5Of fun c : Fin 5 => v0 ∈ cS c3 (c6 ⟨c.1, by omega⟩)) (mask5Of_lt _) (if v0 ∈ cS c3 (c6 5) then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega)
    rw [hvs] at hnv; exact absurd hnv (by decide)
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 0 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b9_r 24 u0_b9_vs u0_b9_t (fun _=>[]) (fun _ _ _=>[]) u0_b9_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b9_sig u0_b9_fl u0_b9_cap
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false true false 0 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b10_r 6 u0_b10_vs u0_b10_t (fun _=>[]) (fun _ _ _=>[]) u0_b10_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b10_sig u0_b10_fl u0_b10_cap
  · exact close_k6_surj_mode_noforce L rfl hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 hsurj1 hhit1 hhit2 hhit3 c6 hc6_inj 13 3 3 3 0 u0_sz u0_ws hL3c (by omega) hsz6 hws6 rfl (by omega) (by omega) (by omega) hb₁c hb₂c hI vstar Vact hVact_disj hnd_out false false false 0 0 0 (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega) u0_b11_r 12 u0_b11_vs u0_b11_t (fun _=>[]) (fun _ _ _=>[]) u0_b11_c hvalid hstar_card (fun h => absurd h (by decide)) u0_b11_sig u0_b11_fl u0_b11_cap


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c sc hpred
  obtain ⟨hmem_list, hguard⟩ := hpred
  simp only [Prod.mk.injEq] at hmem_list
  rcases hmem_list with ⟨hsc0, hsc1, hsc2, hsc3, hsc4, hsc5, hcb1v, hcb2v⟩
  have hcb1 : cb1 = 3 := Fin.ext hcb1v; have hcb2 : cb2 = 3 := Fin.ext hcb2v
  exact close_u0 L rfl hsize hlin hcov hMcore hW12 hd3 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq (hcb1 ▸ hcb1c) (hcb2 ▸ hcb2c) hsc0 hsc1 hsc2 hsc3 hsc4 hsc5 hguard

end
