import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private lemma degI12 (L : Finset B13)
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
  rw [heq2,heq3,heq4] at hsplit
  omega
private def k7Pair (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5) | 5=>(0,6)
  | 6=>(1,2) | 7=>(1,3) | 8=>(1,4) | 9=>(1,5) | 10=>(1,6)
  | 11=>(2,3) | 12=>(2,4) | 13=>(2,5) | 14=>(2,6)
  | 15=>(3,4) | 16=>(3,5) | 17=>(3,6)
  | 18=>(4,5) | 19=>(4,6)
  | _=>(5,6)
private def pop6 (m6 : ℕ) : ℕ :=
  (List.range 6).countP fun c=>Nat.testBit m6 c
private noncomputable def mask6Of (p : Fin 6→ Prop) : ℕ :=
  ∑ c : Fin 6,if p c then 2 ^ c.1 else 0
private lemma mask6_rec (p : Fin 6→ Prop) :
    mask6Of p =
      (if p 0 then 1 else 0)+2*((if p 1 then 1 else 0)+2*((if p 2 then 1 else 0) +
      2*((if p 3 then 1 else 0)+2*((if p 4 then 1 else 0)+2*(if p 5 then 1 else 0))))):=by
  unfold mask6Of
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  have h3 : (3 : Fin 6).1=3:=rfl
  have h4 : (4 : Fin 6).1=4:=rfl
  have h5 : (5 : Fin 6).1=5:=rfl
  rw [h3,h4,h5]
  split_ifs <;> omega
private lemma mask6Of_lt (p : Fin 6→ Prop) : mask6Of p < 64:=by
  rw [mask6_rec];split_ifs <;> omega
private lemma testBit_mask6Of (p : Fin 6→ Prop) (c : Fin 6) :
    Nat.testBit (mask6Of p) c.1=true↔ p c:=by
  rw [mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    fin_cases c <;> simp [h0,h1,h2,h3,h4,h5] <;> decide
private lemma pop6_mask6Of (p : Fin 6→ Prop) :
    pop6 (mask6Of p)=(Finset.univ.filter fun c : Fin 6=>p c).card:=by
  have hcard : (Finset.univ.filter fun c : Fin 6=>p c).card =
      ∑ c : Fin 6,if p c then 1 else 0:=by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [hcard,Fin.sum_univ_six,pop6,mask6_rec]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> by_cases h4 : p 4 <;> by_cases h5 : p 5
  all_goals
    simp only [h0,h1,h2,h3,h4,h5,↓reduceIte]
    decide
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
private def eR7 (nR0 : ℕ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (c : ℕ) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  if Nat.blt r nR0 then rowAN r t
  else match r - nR0 with
    | 0=>(1,0)
    | 1=>(0,1)
    | 2=>(0,2*t.d3)
    | 3=>if t.inC c then (0,0) else (1,0)
    | 4=>if t.inC c then (0,0) else (0,1)
    | _=>(0,0)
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
private def checkInfeasFast (rows : List K7TRow) (nR0 L3c n4 H uc c : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  match lam with
  | []=>false
  | h :: tl =>
    let lamF:=h :: tl
    match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lamF 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      rows.all fun t =>
        match dNL (fun r=>eR7 nR0 rowAN c r t) lamF 0 0 with
        | (ap,an)=>Nat.ble an ap
private def checkCapFast (rows : List K7TRow) (nR0 L3c n4 D H uc c b s mu : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0 with
  | (bp,bn) =>
    Nat.ble (bp+mu*(H*(H - 1))) (bn+s*D*b+mu*(6*L3c+6*n4)) &&
    rows.all fun t =>
      match dNL (fun r=>eR7 nR0 rowAN c r t) lam 0 0 with
      | (ap,an) =>
        let df:=if Nat.blt 0 mu then uc - 1 - b - t.cPrev c else 0
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c - mu*df else 0
        Nat.ble (termA+mu*(4*t.d3+2*t.d4)+an) ap
private def checkUnivCapFast (rows : List K7TRow) (D c b s : ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ) (lam : List (ℕ × ℕ)) : Bool :=
  Nat.blt 0 s &&
  match dNL rowBN lam 0 0 with
  | (bp,bn) =>
    Nat.ble bp (bn+s*D*b) &&
    rows.all fun t =>
      match dNL (fun r=>rowAN r t) lam 0 0 with
      | (ap,an) =>
        let termA:=if t.cAllow c&&Nat.ble (t.cSc c) b then s*t.cX c else 0
        Nat.ble (termA+an) ap
private def checkAllCapFast (rows : List K7TRow) (nR0 L3c n4 D : ℕ) (wsN : ℕ→ ℕ)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap) : Bool :=
  ((List.range 14).all fun H =>
    match hInfeas H with
    | []=>true
    | lam =>
      (lam.all fun rv=>Nat.blt rv.1 (nR0+3)) &&
      checkInfeasFast rows nR0 L3c n4 H 0 0 rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range 14).all fun H =>
      match hInfeas H with
      | _ :: _=>true
      | [] =>
        let ucMax:=min (13 - H) ucLim
        (List.range (ucMax+1)).all fun uc =>
          match cHucInfeas c H uc with
          | []=>true
          | lam=>checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam) &&
  ((List.range 6).all fun c =>
    let ucLim:=13 - wsN c
    (List.range ucLim).all fun b =>
      if Nat.blt 0 b&&!(Nat.beq (ucLim % 2) 0&&Nat.beq b (ucLim - 1)) then
        match capOf c b with
        | FastCap.univ s lam=>checkUnivCapFast rows D c b s rowAN rowBN lam
        | FastCap.byHuc get =>
          (List.range 14).all fun H =>
            match hInfeas H with
            | _ :: _=>true
            | [] =>
              let ucMax:=min (13 - H) ucLim
              (List.range (ucMax+1)).all fun uc =>
                if Nat.blt b uc then
                  match cHucInfeas c H uc with
                  | _ :: _=>true
                  | [] =>
                    match get H uc with
                    | (s,mu,lam) =>
                      if Nat.beq s 0 then
                        checkInfeasFast rows nR0 L3c n4 H uc c rowAN rowBN lam
                      else
                        checkCapFast rows nR0 L3c n4 D H uc c b s mu rowAN rowBN lam
                else true
      else true)
private lemma extRowANat_spec (nR0 : ℕ) (baseA : ℕ→ ℕ→ ℤ) (rowAN : ℕ→ K7TRow→ ℕ × ℕ)
    (rows : List K7TRow) (d3v : ℕ→ ℕ) (inCB : ℕ→ ℕ→ Bool) (c i : ℕ) (hi : i < rows.length)
    (hd3 : (rows.get ⟨i,hi⟩).d3=d3v i)
    (hinC : (rows.get ⟨i,hi⟩).inC c=inCB i c)
    (hrowA : ∀ r < nR0,((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (r : ℕ) :
    ((eR7 nR0 rowAN c r (rows.get ⟨i,hi⟩)).1 : ℤ) -
      ((eR7 nR0 rowAN c r (rows.get ⟨i,hi⟩)).2 : ℤ) =
      extRowA nR0 baseA d3v inCB c r i:=by
  unfold eR7 extRowA
  by_cases hlt : r < nR0
  · simp only [Nat.blt_eq,hlt,decide_true,↓reduceIte];exact hrowA r hlt
  · simp only [Nat.blt_eq,hlt,decide_false,Bool.false_eq_true,↓reduceIte]
    have hr0 : r=nR0∨r=nR0+1∨r=nR0+2∨r=nR0+3∨r=nR0+4∨nR0+5≤ r:=by omega
    rcases hr0 with rfl | rfl | rfl | rfl | rfl | hge
    · simp
    · simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hd3 ⊢;simp [hd3]
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · simp only [Nat.add_sub_cancel_left,List.get_eq_getElem] at hinC ⊢;simp [hinC];split_ifs <;> simp
    · have h1 : r≠nR0:=by omega
      have h2 : r≠nR0+1:=by omega
      have h3 : r≠nR0+2:=by omega
      have h4 : r≠nR0+3:=by omega
      have h5 : r≠nR0+4:=by omega
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma extRowBNat_spec (nR0 L3c n4 H uc : ℕ) (baseB : ℕ→ ℤ) (rowBN : ℕ→ ℕ × ℕ)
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
      have hsub : 5≤ r - nR0:=by omega
      rcases Nat.exists_eq_add_of_le hsub with ⟨k,hk⟩
      simp only [h1,h2,h3,h4,h5,↓reduceIte]
      rw [show r - nR0=k+5 by omega]
      simp
private lemma sparseDot_congr {lam : List (ℕ × ℕ)} {f g : ℕ→ ℤ}
    (h : ∀ p∈lam,f p.1=g p.1) : sDot lam f=sDot lam g:=by
  induction lam with
  | nil=>rfl
  | cons hd tl ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sparseDot_foldl_shift__d2 tl f,sparseDot_foldl_shift__d2 tl g,h hd List.mem_cons_self]
    congr 1
    exact ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
set_option maxHeartbeats 800000 in
private theorem hCap7 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 7)
    (cAct : Fin 6→ Fin 7)
    (ws : Fin 6→ ℕ) (wsN : ℕ→ ℕ)
    (hws : ∀ c : Fin 6,(cS c3 (cAct c)).card=ws c)
    (hwsN : ∀ c : Fin 6,wsN c.1=ws c)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (Vact : B13) (rows : List K7TRow) (nR0 D : ℕ)
    (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < rows.length)
    (rowD : ℕ→ K7TRow) (hrowD : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c3 (cAct c))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c3 (cAct c))
    (hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D)
    (hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true→ (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c)
    (havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (baseA : ℕ→ ℕ→ ℤ) (baseB : ℕ→ ℤ)
    (hbase : ∀ r : ℕ,∑ v∈Vact,baseA r (ty v)≤ baseB r)
    (rowAN : ℕ→ K7TRow→ ℕ × ℕ) (rowBN : ℕ→ ℕ × ℕ)
    (hrowA_eq : ∀ r < nR0,∀ i (hi : i < rows.length),((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i)
    (hrowA_ge : ∀ r≥ nR0,∀ i < rows.length,((rowAN r (rowD i)).1 : ℤ) - ((rowAN r (rowD i)).2 : ℤ)=baseA r i)
    (hrowB_eq : ∀ r < nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hrowB_ge : ∀ r≥ nR0,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r)
    (hInfeas : ℕ→ List (ℕ × ℕ))
    (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ))
    (capOf : ℕ→ ℕ→ FastCap)
    (hchk : checkAllCapFast rows nR0 L3c n4 D wsN rowAN rowBN hInfeas cHucInfeas capOf=true) :
    ∀ c : Fin 6,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>(rowD (ty v)).cAllow c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          (rowD (ty v)).cPrev c.1≤ b),
        (rowD (ty v)).cX c.1≤ D*b:=by
  unfold checkAllCapFast at hchk
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hchk
  obtain ⟨⟨hChkH,hChkCHuc⟩,hChkCap⟩:=hchk
  let d3v : ℕ→ ℕ:=fun i=>(rowD i).d3
  let d4v : ℕ→ ℕ:=fun i=>(rowD i).d4
  let inCB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).inC c
  let allowB : ℕ→ ℕ→ Bool:=fun i c=>(rowD i).cAllow c
  let prevT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cPrev c
  let scT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cSc c
  let XT : ℕ→ ℕ→ ℕ:=fun i c=>(rowD i).cX c
  have hrowA_all : ∀ i (hi : i < rows.length) (r : ℕ),
      ((rowAN r (rows.get ⟨i,hi⟩)).1 : ℤ) - ((rowAN r (rows.get ⟨i,hi⟩)).2 : ℤ)=baseA r i:=fun i hi r=>by
    by_cases hr : r < nR0
    · exact hrowA_eq r hr i hi
    · rw [← hrowD i hi];exact hrowA_ge r (by omega) i hi
  have hrowB_all : ∀ r : ℕ,((rowBN r).1 : ℤ) - ((rowBN r).2 : ℤ)=baseB r:=fun r=>by
    by_cases hr : r < nR0
    · exact hrowB_eq r hr
    · exact hrowB_ge r (by omega)
  have hInfeas_sound : ∀ (c : Fin 6) (H uc : ℕ) (lam : List (ℕ × ℕ)),
      (∀ r : ℕ,∑ v∈Vact,extRowA nR0 baseA d3v inCB c.1 r (ty v)≤ extRowB nR0 L3c n4 H uc baseB r) →
      checkInfeasFast rows nR0 L3c n4 H uc c.1 rowAN rowBN lam=true→ False:=by
    intro c H uc lam hext hci
    unfold checkInfeasFast at hci
    cases lam with
    | nil=>simp at hci
    | cons hd tl =>
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci
      obtain ⟨hrhs,hcols⟩:=hci
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext (hd :: tl) ?_ ?_
      · intro v hv
        have hi : ty v < rows.length:=hty_lt v hv
        have hmem : rows.get ⟨ty v,hi⟩∈rows:=List.get_mem rows ⟨ty v,hi⟩
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) hmem
        have hdot:=dNLeq (fun r=>eR7 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
          (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) (hd :: tl)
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
    unfold checkUnivCapFast at hcb_ok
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
    have huc_le_Vact : uc≤ 13 - H:=by
      have : uc≤ Vact.card:=card_le_card (filter_subset _ _)
      omega
    have huc_le_ws : uc≤ 13 - ws c:=by
      have hsub : Vact.filter (fun v=>v∉cS c3 (cAct c))⊆Finset.univ \ cS c3 (cAct c) :=
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hcard:=card_le_card hsub
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c] at hcard
      exact hcard
    have hAc_sub_uc : Ac⊆Vact.filter (fun v=>v∉cS c3 (cAct c)):=fun v hv=>by
      obtain ⟨hvV,hal,_⟩:=mem_filter.mp hv
      exact mem_filter.mpr ⟨hvV,hallow_disj v hvV c hal⟩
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
        rw [hVeq]
        dsimp only at hrb;rw [hL3c,hn4] at hrb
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
      exfalso
      unfold checkInfeasFast at hci0
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hci0
      obtain ⟨hrhs,hcols⟩:=hci0
      refine farkas_direct_infeas Vact ty (extRowA nR0 baseA d3v inCB c.1)
        (extRowB nR0 L3c n4 H uc baseB) hext_rows (hd :: tl) ?_ ?_
      · intro v hv
        have hi:=hty_lt v hv
        have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
        have hdot:=dNLeq (fun r=>eR7 nR0 rowAN 0 r (rows.get ⟨ty v,hi⟩))
          (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v))
          (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB 0 (ty v) hi
            (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
            (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) (hd :: tl)
        have hcg : sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB 0 r (ty v)) =
            sDot (hd :: tl) (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v)) :=
          sparseDot_congr fun p hp=>by
            have hltp : p.1 < nR0+3:=hlt3 p hp
            unfold extRowA
            by_cases h1 : p.1 < nR0;simp [h1]
            by_cases h2 : p.1=nR0;simp [h1,h2]
            by_cases h3 : p.1=nR0+1;simp [h1,h2,h3]
            by_cases h4 : p.1=nR0+2;simp [h1,h2,h3,h4]
            omega
        rw [← hcg];omega
      · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H 0 rowBN)
          (extRowB nR0 L3c n4 H 0 baseB) (extRowBNat_spec nR0 L3c n4 H 0 baseB rowBN hrowB_eq) (hd :: tl)
        have hcg : sDot (hd :: tl) (extRowB nR0 L3c n4 H 0 baseB) =
            sDot (hd :: tl) (extRowB nR0 L3c n4 H uc baseB) :=
          sparseDot_congr fun p hp=>by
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
          unfold checkCapFast at hslice_uc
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
              have h1:=card_le_card hsub1
              omega
            have hsum_le : ∑ v∈Ac,(uc - 1 - b - prevT (ty v) c.1) ≤
                ∑ v∈Vact,(Vact.filter fun w=>nonL2Rel L v w).card :=
              (sum_le_sum hdf_le).trans (sum_le_sum_of_subset hAc_sub)
            rw [hsum_d] at hbc
            change _+(6*L3c+6*n4)≤ _+H*(H - 1) at hbc
            omega
          refine farkas_direct_bcpen_cap Vact Ac hAc_sub ty (fun i=>XT i c.1)
            (fun i=>uc - 1 - b - prevT i c.1) d3v d4v D b L3c n4 H hPAA
            (extRowA nR0 baseA d3v inCB c.1) (extRowB nR0 L3c n4 H uc baseB) hext_rows
            s_lam mu hs_pos lam ?_ ?_ ?_
          · intro v hvA
            have hvV:=hAc_sub hvA;have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hin:=hinAc v hvA
            have hdot:=dNLeq (fun r=>eR7 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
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
                (dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by
              by_cases hmu0 : mu=0
              · subst hmu0;simp at hcol ⊢;omega
              · have hmup : 0 < mu:=by omega
                rw [if_pos hmup] at hcol;exact hcol
            have hcolZ : (((s_lam*XT (ty v) c.1 - mu*(uc - 1 - b - prevT (ty v) c.1) : ℕ) : ℤ) +
                ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ)) ≤
                ((dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · intro v hvV _
            have hi:=hty_lt v hvV
            have hcol:=hcols (rows.get ⟨ty v,hi⟩) (List.get_mem rows ⟨ty v,hi⟩)
            have hdot:=dNLeq (fun r=>eR7 nR0 rowAN c.1 r (rows.get ⟨ty v,hi⟩))
              (fun r=>extRowA nR0 baseA d3v inCB c.1 r (ty v))
              (fun r=>extRowANat_spec nR0 baseA rowAN rows d3v inCB c.1 (ty v) hi
                (by rw [← hrowD (ty v) hi]) (by rw [← hrowD (ty v) hi])
                (fun r' hr'=>hrowA_eq r' hr' (ty v) hi) r) lam
            have hd3e : (rows.get ⟨ty v,hi⟩).d3=d3v (ty v):=by rw [← hrowD (ty v) hi]
            have hd4e : (rows.get ⟨ty v,hi⟩).d4=d4v (ty v):=by rw [← hrowD (ty v) hi]
            rw [hd3e,hd4e] at hcol
            simp only [List.get_eq_getElem] at hcol hdot
            have hcol_nat : mu*(4*d3v (ty v)+2*d4v (ty v)) +
                (dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 ≤
                (dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1:=by omega
            have hcolZ : ((mu*(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) +
                ((dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).2 : ℤ) ≤
                ((dNL (fun r=>eR7 nR0 rowAN c.1 r rows[ty v]) lam 0 0).1 : ℤ):=by
              exact_mod_cast hcol_nat
            push_cast at hcolZ ⊢;linarith
          · have hdotB:=dNLeq (extRowBNat nR0 L3c n4 H uc rowBN)
              (extRowB nR0 L3c n4 H uc baseB) (extRowBNat_spec nR0 L3c n4 H uc baseB rowBN hrowB_eq) lam
            have hrhsZ : ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).1 : ℤ) +
                ((mu*(H*(H - 1)) : ℕ) : ℤ) ≤
                ((dNL (extRowBNat nR0 L3c n4 H uc rowBN) lam 0 0).2 : ℤ) +
                ((s_lam*D*b : ℕ) : ℤ)+((mu*(6*L3c+6*n4) : ℕ) : ℤ):=by
              exact_mod_cast hrhs
            push_cast at hrhsZ ⊢;linarith
private def cWt6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  ∑ B∈Finset.univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSz6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  (Finset.univ.filter (fun B : ↑L3=>f B=c)).card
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
private lemma mL3i {L L3 : Finset B13} (h : L3=L.filter fun b=>3≤ b.card) {b : B13} :
    b∈L3↔ b∈L∧3≤ b.card:=by rw [h,mem_filter]
private lemma mem_L3_iff__d2 {L L3 : Finset B13} (h : L3=L.filter fun b=>3≤ b.card) {b : B13} :
    b∈L3↔ b∈L∧3≤ b.card:=by rw [h,mem_filter]
private def s7I7 (t : K7TRow) (c : ℕ) : Bool :=
  if Nat.blt c 6 then t.inC c else Nat.beq t.sl 1
private def s7MOD (szs ws : ℕ→ ℕ) : ℕ :=
  (sumNat 6 fun c =>
    let n4c:=ws c - 3*szs c
    (szs c - n4c)*(1+n4c))+1
private def s7AN (splitNew cb1 cb2 : ℕ) (hasStar : Bool) (r : ℕ) (t : K7TRow) : ℕ × ℕ :=
  let splitB4:=!(Nat.beq cb1 cb2)
  if Nat.blt r 9 then
    match r with
    | 0=>(1,0)
    | 1=>(t.d3,0)
    | 2=>(t.d4,0)
    | 3=>(5,t.d3)
    | 4=>(1,t.d4)
    | 5=>(t.sl,0)
    | 6=>if Nat.beq t.d4 0 then (1,0) else (0,0)
    | 7=>if Nat.beq t.d4 0 then (5,t.d3) else (0,0)
    | _=>(2*t.d3+t.d4,5+t.sl)
  else if Nat.blt r 23 then
    let c:=(r - 9) / 2
    let sub:=(r - 9) % 2
    let ic:=s7I7 t c
    if Nat.beq sub 0 then (if ic then (1,0) else (0,0))
    else (if ic then (0,0) else (1,0))
  else if Nat.blt r 65 then
    let p:=(r - 23) / 2
    let sub:=(r - 23) % 2
    let (c1,c2):=k7Pair p
    let i1:=s7I7 t c1
    let i2:=s7I7 t c2
    if Nat.beq sub 0 then (if i1&&i2 then (1,0) else (0,0))
    else (if (!i1)&&(!i2) then (1,0) else (0,0))
  else if Nat.blt r 83 then
    if !splitB4 then (0,0)
    else
      let b1:=Nat.beq t.b4 1
      let b2:=Nat.beq t.b4 2
      if Nat.blt r 69 then
        match r - 65 with
        | 0=>if b1 then (1,0) else (0,0)
        | 1=>if b2 then (1,0) else (0,0)
        | 2=>if !b1 then (1,0) else (0,0)
        | _=>if !b2 then (1,0) else (0,0)
      else
        let c:=(r - 69) / 2
        let sub:=(r - 69) % 2
        let ic:=s7I7 t c
        if Nat.beq c cb1 then
          if Nat.beq sub 0 then (if ic&&(!b1) then (1,0) else (0,0))
          else (if ic&&b2 then (1,0) else (0,0))
        else if Nat.beq c cb2 then
          if Nat.beq sub 0 then (if ic&&(!b2) then (1,0) else (0,0))
          else (if ic&&b1 then (1,0) else (0,0))
        else
          if Nat.beq sub 0 then (if ic&&b1 then (1,0) else (0,0))
          else (if ic&&b2 then (1,0) else (0,0))
  else if Nat.beq r 83 then
    if hasStar&&t.isS then (1,0) else (0,0)
  else if Nat.beq r 84 then
    if hasStar&&t.isS then (0,1) else (0,0)
  else (0,0)
private def s7BN (L3c splitNew cb1 cb2 I : ℕ) (szs ws : ℕ→ ℕ) (hasStar : Bool) (r : ℕ) : ℕ × ℕ :=
  let splitB4:=!(Nat.beq cb1 cb2)
  let ws7 (c : ℕ) : ℕ:=if Nat.blt c 6 then ws c else 3
  let szs7 (c : ℕ) : ℕ:=if Nat.blt c 6 then szs c else 1
  if Nat.blt r 9 then
    match r with
    | 0=>(13,I)
    | 1=>(3*L3c+2,2*I)
    | 2=>(8,2*I)
    | 3=>(63,3*L3c)
    | 4=>(6,0)
    | 5=>(3,0)
    | 6=>(5+I,0)
    | 7=>(5*(5+I),s7MOD szs ws)
    | _=>(6*L3c,56+I)
  else if Nat.blt r 23 then
    let c:=(r - 9) / 2
    let sub:=(r - 9) % 2
    if Nat.beq sub 0 then
      (ws7 c,if splitB4&&(Nat.beq c cb1||Nat.beq c cb2) then I else 0)
    else (13,ws7 c)
  else if Nat.blt r 65 then
    let p:=(r - 23) / 2
    let sub:=(r - 23) % 2
    let (c1,c2):=k7Pair p
    let disjSp:=Nat.beq c1 splitNew&&Nat.beq c2 6
    if Nat.beq sub 0 then
      if disjSp then (0,0)
      else (szs7 c1*szs7 c2,if splitB4&&Nat.beq c1 cb1&&Nat.beq c2 cb2 then I else 0)
    else
      (13+(if disjSp then 0 else szs7 c1*szs7 c2),ws7 c1+ws7 c2)
  else if Nat.blt r 83 then
    if !splitB4 then (0,0)
    else if Nat.blt r 69 then
      match r - 65 with
      | 0=>(4,I)
      | 1=>(4,I)
      | 2=>(9,0)
      | _=>(9,0)
    else
      let c:=(r - 69) / 2
      let sub:=(r - 69) % 2
      if Nat.beq c cb1 then
        if Nat.beq sub 0 then (ws7 cb1,4) else (szs7 cb1,I)
      else if Nat.beq c cb2 then
        if Nat.beq sub 0 then (ws7 cb2,4) else (szs7 cb2,I)
      else (szs7 c,0)
  else if Nat.beq r 83 then
    if hasStar then (1,0) else (0,0)
  else if Nat.beq r 84 then
    if hasStar then (0,1) else (0,0)
  else (0,0)
private def s7BA (splitNew cb1 cb2 : ℕ) (hasStar : Bool) (rowD : ℕ→ K7TRow) (r i : ℕ) : ℤ :=
  let p:=s7AN splitNew cb1 cb2 hasStar r (rowD i)
  (p.1 : ℤ) - (p.2 : ℤ)
private def s7BB (L3c splitNew cb1 cb2 I : ℕ) (szs ws : ℕ→ ℕ) (hasStar : Bool) (r : ℕ) : ℤ :=
  let p:=s7BN L3c splitNew cb1 cb2 I szs ws hasStar r
  (p.1 : ℤ) - (p.2 : ℤ)
private def s7CH (szs6 ws6 n4s6 : ℕ→ ℕ) (a b s : ℕ) : Bool :=
  if Nat.beq a b then false
  else if Nat.ble 2 (szs6 a) then Nat.blt (ws6 a) (ws6 b+s)
  else
    ((List.range 6).any fun d =>
      !Nat.beq d a&&!Nat.beq d b&&Nat.ble 2 (szs6 d) &&
      ((Nat.blt (n4s6 d) (szs6 d)&&Nat.blt (3*(ws6 d - 3)) (s*ws6 b)) ||
       (Nat.blt 0 (n4s6 d)&&Nat.blt (4*(ws6 d - 4)) (s*ws6 b)))) ||
    (Nat.beq s 4&&Nat.ble 2 (szs6 b)&&Nat.blt (n4s6 b) (szs6 b)&&Nat.blt 3 (ws6 b))
private def s7Bn (szs6 ws6 n4s6 order : ℕ→ ℕ) (splitNew cb1 cb2 m6 sl b4id c : ℕ) : ℕ :=
  if Nat.beq c splitNew then 0
  else
    let splitB4:=!(Nat.beq cb1 cb2)
    let cbMe:=if Nat.beq b4id 0 then 99 else if splitB4 then (if Nat.beq b4id 1 then cb1 else cb2) else cb1
    let slB:=if Nat.beq sl 1&&s7CH szs6 ws6 n4s6 (order splitNew) (order c) 3 then 1 else 0
    let fB:=(List.range 6).countP fun f =>
      Nat.testBit m6 f &&
      let bsz:=if Nat.beq f cbMe then 4 else 3
      s7CH szs6 ws6 n4s6 (order f) (order c) bsz
    slB+fB
private def s7AB (szs6 ws6 n4s6 order ws : ℕ→ ℕ) (splitNew cb1 cb2 avfMode c5New m6 sl b4id : ℕ) (isS : Bool) (c : ℕ) : ℕ :=
  let d3:=pop6 m6+sl
  let d4:=if Nat.beq b4id 0 then 0 else 1
  let d2:=12 - 2*d3 - d4
  let raw:=d2+s7Bn szs6 ws6 n4s6 order splitNew cb1 cb2 m6 sl b4id c - ws c
  let fl1 :=
    (Nat.beq avfMode 1&&!isS) ||
    (Nat.beq avfMode 2&&!Nat.testBit m6 c5New&&c != c5New)
  if fl1 then max raw 1 else raw
private def sp7DfltRow : K7TRow :=
  { d3:=0,d4:=0,sl:=0,nd:=0,m6:=0,b4:=0,isS:=false,
    al:=0,pg:=0,
    av0:=0,pr0:=0,sc0:=0,x0:=0,av1:=0,pr1:=0,sc1:=0,x1:=0,
    av2:=0,pr2:=0,sc2:=0,x2:=0,av3:=0,pr3:=0,sc3:=0,x3:=0,
    av4:=0,pr4:=0,sc4:=0,x4:=0,av5:=0,pr5:=0,sc5:=0,x5:=0 }
private def checkSP7SigTableFast (rows : List K7TRow) (szs6 ws6 n4s6 order ws : ℕ→ ℕ)
    (splitNew cb1 cb2 avfMode c5New : ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ) : Bool :=
  let nTF:=rows.length
  let splitB4:=!(Nat.beq cb1 cb2)
  (List.range 64).all fun m6 =>
  (List.range 2).all fun sl =>
  (List.range 3).all fun b4id =>
  [false,true].all fun isS =>
    if validSig m6 sl b4id isS then
      let i:=tyOf m6 sl b4id isS
      let t:=rows.getD i sp7DfltRow
      let d3:=pop6 m6+sl
      let d4:=if Nat.beq b4id 0 then 0 else 1
      let d2:=12 - 2*d3 - d4
      let rem:=if isS then (if Nat.beq sl 1 then 6 else 7) else (if Nat.beq sl 1 then 5 else 6)
      Nat.blt i nTF &&
      Nat.beq t.d3 d3&&Nat.beq t.d4 d4&&Nat.beq t.sl sl &&
      (t.isS==isS) &&
      (if splitB4 then Nat.beq t.b4 b4id else true) &&
      Nat.ble (d2 - t.nd) rem &&
      (List.range 6).all fun c =>
        (t.inC c==Nat.testBit m6 c) &&
        (if t.cAllow c then
          (!Nat.testBit m6 c) &&
          Nat.ble (t.cAvf c) (s7AB szs6 ws6 n4s6 order ws splitNew cb1 cb2 avfMode c5New m6 sl b4id isS c)
        else true)
    else true
private lemma exists_split_3block_k7 {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (order : Fin 6→ Fin 6) (hord_inj : Function.Injective order)
    (splitNew : Fin 6)
    (hhas3 : ∃ B : ↑L3,c3 B=c6 (order splitNew)∧B.1.card=3) :
    ∃ (c7 : ↑L3→ Fin 7) (Bsp : ↑L3),
      (∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B)∧
      c3 Bsp=c6 (order splitNew)∧Bsp.1.card=3∧c7 Bsp=6∧
      (∀ A : ↑L3,A≠Bsp→ ∀ c : Fin 6,c7 A=⟨c.1,by omega⟩↔ c3 A=c6 (order c))∧
      (cS c7 6=Bsp.1)∧
      (Disjoint (cS c7 ⟨splitNew.1,by omega⟩) (cS c7 6))∧
      (∀ c : Fin 6,c≠splitNew→ cS c7 ⟨c.1,by omega⟩=cS c3 (c6 (order c)))∧
      (∀ c : Fin 6,c≠splitNew →
        (Finset.univ.filter fun B : ↑L3=>c7 B=⟨c.1,by omega⟩).card=cSz6 c3 (c6 (order c)))∧
      ((Finset.univ.filter fun B : ↑L3=>c7 B=⟨splitNew.1,by omega⟩).card+1 =
        cSz6 c3 (c6 (order splitNew)))∧
      ((cS c7 ⟨splitNew.1,by omega⟩).card+3=(cS c3 (c6 (order splitNew))).card):=by
  obtain ⟨Bsp,hBsp_c,hBsp_3⟩:=hhas3
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hord_bij : Function.Bijective order:=Finite.injective_iff_bijective.mp hord_inj
  let invC (x : Fin 6) : Fin 6:=(hord_bij.2 (hc6_bij.2 x).choose).choose
  have hinv_spec : ∀ x : Fin 6,c6 (order (invC x))=x:=fun x=>by
    dsimp only [invC]
    rw [(hord_bij.2 (hc6_bij.2 x).choose).choose_spec,(hc6_bij.2 x).choose_spec]
  have hinv_eq : ∀ x : Fin 6,∀ c : Fin 6,invC x=c↔ x=c6 (order c):=fun x c=>by
    constructor
    · intro h;rw [← h,hinv_spec]
    · intro h;exact hord_inj (hc6_inj ((hinv_spec x).trans h))
  let c7 : ↑L3→ Fin 7:=fun A=>if A=Bsp then 6 else ⟨(invC (c3 A)).1,by omega⟩
  have hc7_prop : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B:=by
    intro A B hAB hint heq;dsimp only [c7] at heq
    by_cases hA : A=Bsp <;> by_cases hB : B=Bsp
    · exact hAB (hA.trans hB.symm)
    · rw [if_pos hA,if_neg hB] at heq;have:=congrArg Fin.val heq;dsimp at this;omega
    · rw [if_neg hA,if_pos hB] at heq;have:=congrArg Fin.val heq;dsimp at this;omega
    · rw [if_neg hA,if_neg hB] at heq
      have h1 : invC (c3 A)=invC (c3 B):=Fin.ext (Fin.mk.inj heq)
      exact hc3 A B hAB hint ((hinv_spec (c3 A)).symm.trans ((congrArg (fun z=>c6 (order z)) h1).trans (hinv_spec (c3 B))))
  have hS6 : cS c7 6=Bsp.1:=by
    ext v;simp only [mcS,c7];constructor
    · rintro ⟨A,hA,hv⟩
      by_cases hAB : A=Bsp
      · exact hAB ▸ hv
      · rw [if_neg hAB] at hA;have:=congrArg Fin.val hA;dsimp at this;omega
    · intro hv;exact ⟨Bsp,by rw [if_pos rfl],hv⟩
  have hdisj_sp : Disjoint (cS c7 ⟨splitNew.1,by omega⟩) (cS c7 6):=by
    rw [hS6,Finset.disjoint_left];intro v hv1 hv2
    obtain ⟨A,hA,hvA⟩:=mcS.mp hv1
    dsimp only [c7] at hA
    by_cases hAB : A=Bsp
    · rw [if_pos hAB] at hA;have:=congrArg Fin.val hA;dsimp at this;omega
    · rw [if_neg hAB] at hA
      have hAc : c3 A=c6 (order splitNew):=(hinv_eq (c3 A) splitNew).mp (Fin.ext (Fin.mk.inj hA))
      exact hc3 A Bsp hAB ⟨v,mem_inter.mpr ⟨hvA,hv2⟩⟩ (hAc.trans hBsp_c.symm)
  have hSne : ∀ c : Fin 6,c≠splitNew→ cS c7 ⟨c.1,by omega⟩=cS c3 (c6 (order c)):=by
    intro c hcne;ext v;simp only [mcS,c7];constructor
    · rintro ⟨A,hA,hv⟩
      by_cases hAB : A=Bsp
      · rw [if_pos hAB] at hA;have:=congrArg Fin.val hA;dsimp at this;omega
      · rw [if_neg hAB] at hA
        exact ⟨A,(hinv_eq (c3 A) c).mp (Fin.ext (Fin.mk.inj hA)),hv⟩
    · rintro ⟨A,hA,hv⟩
      have hAB : A≠Bsp:=fun h=>by
        have:=hA.symm.trans ((congrArg c3 h).trans hBsp_c)
        exact hcne (hord_inj (hc6_inj this))
      refine ⟨A,?_,hv⟩
      rw [if_neg hAB];exact Fin.ext (congrArg (Fin.val : Fin 6→ ℕ) ((hinv_eq (c3 A) c).mpr hA))
  have hcls_ne : ∀ c : Fin 6,c≠splitNew →
      (Finset.univ.filter fun B : ↑L3=>c7 B=⟨c.1,by omega⟩) =
      (Finset.univ.filter fun B : ↑L3=>c3 B=c6 (order c)):=by
    intro c hcne;ext A;simp only [mem_filter,mem_univ,true_and,c7]
    by_cases hAB : A=Bsp
    · subst hAB;simp only [↓reduceIte,hBsp_c]
      constructor
      · intro h;have:=congrArg Fin.val h;dsimp at this;omega
      · intro h;exact absurd (hord_inj (hc6_inj h)) hcne.symm
    · rw [if_neg hAB]
      exact ⟨fun h=>(hinv_eq (c3 A) c).mp (Fin.ext (Fin.mk.inj h)),
             fun h=>Fin.ext (congrArg (Fin.val : Fin 6→ ℕ) ((hinv_eq (c3 A) c).mpr h))⟩
  have hcls_sp : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 (order splitNew)) =
      insert Bsp (Finset.univ.filter fun B : ↑L3=>c7 B=⟨splitNew.1,by omega⟩):=by
    ext A;simp only [mem_filter,mem_univ,true_and,mem_insert,c7]
    by_cases hAB : A=Bsp
    · subst hAB;simp [hBsp_c]
    · rw [if_neg hAB];simp only [hAB,false_or]
      exact ⟨fun h=>Fin.ext (congrArg (Fin.val : Fin 6→ ℕ) ((hinv_eq (c3 A) splitNew).mpr h)),
             fun h=>(hinv_eq (c3 A) splitNew).mp (Fin.ext (Fin.mk.inj h))⟩
  have hnot_sp : Bsp∉Finset.univ.filter (fun B : ↑L3=>c7 B=⟨splitNew.1,by omega⟩):=by
    simp only [mem_filter,mem_univ,true_and,c7,↓reduceIte]
    intro h;have:=congrArg Fin.val h;dsimp at this;omega
  have hSsp_un : cS c3 (c6 (order splitNew))=cS c7 ⟨splitNew.1,by omega⟩∪Bsp.1:=by
    ext v;simp only [mem_union,mcS]
    constructor
    · rintro ⟨A,hA,hv⟩
      by_cases hAB : A=Bsp
      · right;exact hAB ▸ hv
      · left;refine ⟨A,?_,hv⟩;dsimp only [c7];rw [if_neg hAB]
        exact Fin.ext (congrArg (Fin.val : Fin 6→ ℕ) ((hinv_eq (c3 A) splitNew).mpr hA))
    · rintro (⟨A,hA,hv⟩ | hv)
      · dsimp only [c7] at hA
        by_cases hAB : A=Bsp
        · rw [if_pos hAB] at hA;have:=congrArg Fin.val hA;dsimp at this;omega
        · rw [if_neg hAB] at hA;exact ⟨A,(hinv_eq (c3 A) splitNew).mp (Fin.ext (Fin.mk.inj hA)),hv⟩
      · exact ⟨Bsp,hBsp_c,hv⟩
  refine ⟨c7,Bsp,hc7_prop,hBsp_c,hBsp_3,by simp [c7],?_,hS6,hdisj_sp,hSne,?_,?_,?_⟩
  · intro A hAB c;dsimp only [c7];rw [if_neg hAB]
    exact ⟨fun h=>(hinv_eq (c3 A) c).mp (Fin.ext (Fin.mk.inj h)),
           fun h=>Fin.ext (congrArg (Fin.val : Fin 6→ ℕ) ((hinv_eq (c3 A) c).mpr h))⟩
  · intro c hcne;rw [hcls_ne c hcne];rfl
  · have h:=congrArg Finset.card hcls_sp;rw [card_insert_of_notMem hnot_sp] at h;unfold cSz6;omega
  · have h:=congrArg Finset.card hSsp_un
    rw [card_union_of_disjoint (hS6 ▸ hdisj_sp),hBsp_3] at h;omega
private lemma sp7CanHit_sound {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (b₁ b₂ : B13) (hne12 : b₁≠b₂) (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c3 : ↑L3→ Fin 6) (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (szs6 ws6 n4s6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hn46 : ∀ i : Fin 6,(Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4).card=n4s6 i.1)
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
    (hch : s7CH szs6 ws6 n4s6 a.1 b.1 s=true) :
    ∃ B : ↑L3,c3 B=c6 b∧(A.1∩B.1).Nonempty:=by
  have hex_3 : ∀ i : Fin 6,n4s6 i.1 < szs6 i.1→ ∃ C : ↑L3,c3 C=c6 i∧C.1.card=3:=by
    intro i hlt
    have hcard_lt : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4).card <
        (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i).card:=by
      change _ < cSz6 c3 (c6 i);rw [hn46 i,hsz6 i];exact hlt
    have hsub : (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4) ⊆
        (Finset.univ.filter fun B : ↑L3=>c3 B=c6 i):=fun B hB=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hB).2.1⟩
    obtain ⟨C,hC1,hC2⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun heq=>by rw [heq] at hcard_lt;omega⟩)
    have hCc : c3 C=c6 i:=(mem_filter.mp hC1).2
    have hCne4 : C.1.card≠4:=fun h4=>hC2 (mem_filter.mpr ⟨mem_univ _,hCc,h4⟩)
    have hCL:=(mem_L3_iff__d2 hL3_def).mp C.2
    have hCle4 : C.1.card≤ 4:=by
      by_cases h1 : C.1=b₁;rw [h1,hb₁4]
      by_cases h2 : C.1=b₂;rw [h2,hb₂4]
      exact (hrest3 C.1 hCL.1 h1 h2).trans (by omega)
    exact ⟨C,hCc,by omega⟩
  have hex_4 : ∀ i : Fin 6,0 < n4s6 i.1→ ∃ C : ↑L3,c3 C=c6 i∧C.1.card=4:=by
    intro i hpos
    obtain ⟨C,hC⟩:=card_pos.mp (by rw [hn46 i];exact hpos)
    exact ⟨C,(mem_filter.mp hC).2.1,(mem_filter.mp hC).2.2⟩
  unfold s7CH at hch
  by_cases hab : a.1=b.1
  · simp [hab] at hch
  · rw [if_neg (by simp [Nat.beq_eq,hab])] at hch
    have hab' : c6 a≠c6 b:=fun h=>hab (congrArg Fin.val (hc6_inj h))
    by_cases ha2 : 2≤ szs6 a.1
    · rw [if_pos (Nat.ble_eq.mpr ha2)] at hch
      have hlt : ws6 a.1 < ws6 b.1+s:=Nat.blt_eq.mp hch
      exact hhit1 (c6 a) (c6 b) hab' (by rw [hsz6 a];exact ha2) A hAa (by rw [hws6 a,hws6 b,hAs];exact hlt)
    · rw [if_neg (by simp [Nat.ble_eq,ha2])] at hch
      have ha_pos : 1≤ cSz6 c3 (c6 a):=card_pos.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hAa⟩⟩
      have ha1 : cSz6 c3 (c6 a)=1:=by rw [hsz6 a] at ha_pos ⊢;omega
      simp only [Bool.or_eq_true,List.any_eq_true,List.mem_range,
        Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at hch
      rcases hch with ⟨d_nat,hd6,⟨⟨⟨hda,hdb⟩,hd2⟩,h34⟩⟩ | ⟨⟨⟨hs4,hb2⟩,hnb⟩,hwb3⟩
      · let d : Fin 6:=⟨d_nat,hd6⟩
        have hda' : c6 d≠c6 a:=fun h=>hda (congrArg Fin.val (hc6_inj h))
        have hdb' : c6 d≠c6 b:=fun h=>hdb (congrArg Fin.val (hc6_inj h))
        rcases h34 with ⟨hn3,hlt3⟩ | ⟨hn4,hlt4⟩
        · obtain ⟨C,hCd,hC3⟩:=hex_3 d hn3
          exact hhit2 (c6 a) (c6 b) (c6 d) hab' hda' hdb' ha1 (by rw [hsz6 d];exact hd2) A hAa C hCd
            (by rw [hws6 d,hws6 b,hC3,hAs];exact hlt3)
        · obtain ⟨C,hCd,hC4⟩:=hex_4 d hn4
          exact hhit2 (c6 a) (c6 b) (c6 d) hab' hda' hdb' ha1 (by rw [hsz6 d];exact hd2) A hAa C hCd
            (by rw [hws6 d,hws6 b,hC4,hAs];exact hlt4)
      · obtain ⟨C,hCb,hC3⟩:=hex_3 b hnb
        exact hhit3 (c6 a) (c6 b) hab' ha1 (by rw [hsz6 b];exact hb2) A hAa (hAs.trans hs4) C hCb hC3 (by rw [hws6 b];exact hwb3)
private lemma card_block_inter_colorSupp_le7 {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c7 : ↑L3→ Fin 7) (b : B13) (hbL : b∈L)
    (c : Fin 7) (hnot : ∀ B : ↑L3,c7 B=c→ B.1≠b) :
    (b∩cS c7 c).card≤ (Finset.univ.filter fun B : ↑L3=>c7 B=c).card:=by
  let cls:=Finset.univ.filter fun B : ↑L3=>c7 B=c
  have hsub : b∩cS c7 c⊆cls.biUnion fun B=>b∩B.1:=by
    intro v hv;obtain ⟨hvb,hvS⟩:=mem_inter.mp hv;obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hBc⟩,mem_inter.mpr ⟨hvb,hvB⟩⟩
  calc (b∩cS c7 c).card≤ (cls.biUnion fun B=>b∩B.1).card:=card_le_card hsub
    _≤ ∑ B∈cls,(b∩B.1).card:=card_biUnion_le
    _≤ ∑ _B∈cls,1:=sum_le_sum fun B hB =>
        hlin b hbL B.1 ((mem_L3_iff__d2 hL3_def).mp B.2).1 (hnot B (mem_filter.mp hB).2).symm
    _=cls.card:=by rw [sum_const,smul_eq_mul,mul_one]
private lemma card_colorSupp_inter_le7 {L L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c7 : ↑L3→ Fin 7) (c1 c2 : Fin 7) (hne : c1≠c2) :
    (cS c7 c1∩cS c7 c2).card ≤
      (Finset.univ.filter fun B : ↑L3=>c7 B=c1).card *
      (Finset.univ.filter fun B : ↑L3=>c7 B=c2).card:=by
  let cls1:=Finset.univ.filter fun B : ↑L3=>c7 B=c1
  have hsub : cS c7 c1∩cS c7 c2⊆cls1.biUnion fun B=>B.1∩cS c7 c2:=by
    intro v hv;obtain ⟨hv1,hv2⟩:=mem_inter.mp hv;obtain ⟨B,hB1,hvB⟩:=mcS.mp hv1
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hB1⟩,mem_inter.mpr ⟨hvB,hv2⟩⟩
  calc (cS c7 c1∩cS c7 c2).card≤ (cls1.biUnion fun B=>B.1∩cS c7 c2).card:=card_le_card hsub
    _≤ ∑ B∈cls1,(B.1∩cS c7 c2).card:=card_biUnion_le
    _≤ ∑ _B∈cls1,(Finset.univ.filter fun B : ↑L3=>c7 B=c2).card:=sum_le_sum fun B hB =>
        card_block_inter_colorSupp_le7 hL3_def hlin c7 B.1 ((mem_L3_iff__d2 hL3_def).mp B.2).1 c2
          fun B' hB' heq=>hne ((mem_filter.mp hB).2.symm.trans ((congrArg c7 (Subtype.ext heq)).symm.trans hB'))
    _=_:=by rw [sum_const,smul_eq_mul]
private lemma colorSupp_card_eq_sum7 {L3 : Finset B13}
    (c7 : ↑L3→ Fin 7) (hc7 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B) (c : Fin 7) :
    (cS c7 c).card=∑ B∈Finset.univ.filter (fun B : ↑L3=>c7 B=c),B.1.card:=by
  have heq : cS c7 c=(Finset.univ.filter fun B : ↑L3=>c7 B=c).biUnion fun B=>B.1:=by
    ext v;simp [mcS]
  rw [heq]
  refine card_biUnion fun A hA B hB hne=>Finset.disjoint_left.mpr fun v hvA hvB=>?_
  exact hc7 A B hne ⟨v,mem_inter.mpr ⟨hvA,hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
set_option maxHeartbeats 2400000 in
private theorem hbase_k6_sp7 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hd3_le5 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 5)
    (b₁ b₂ : B13) (hb₁L : b₁∈L) (hb₂L : b₂∈L) (hne12 : b₁≠b₂)
    (hb₁4 : b₁.card=4) (hb₂4 : b₂.card=4)
    (hrest3 : ∀ b∈L,b≠b₁→ b≠b₂→ b.card≤ 3)
    (c7 : ↑L3→ Fin 7) (hc7 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B)
    (L3c splitNew cb1 cb2 I : ℕ) (szs ws : ℕ→ ℕ)
    (hL3c : L3.card=L3c) (hsp_lt : splitNew < 6) (hcb1_lt : cb1 < 6) (hcb2_lt : cb2 < 6)
    (hb₁c : ∃ h1 : b₁∈L3,c7 ⟨b₁,h1⟩=⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c7 ⟨b₂,h2⟩=⟨cb2,by omega⟩)
    (hI : (b₁∩b₂).card=I)
    (hsz7 : ∀ c : Fin 6,(Finset.univ.filter fun B : ↑L3=>c7 B=⟨c.1,by omega⟩).card=szs c.1)
    (hws7 : ∀ c : Fin 6,(cS c7 ⟨c.1,by omega⟩).card=ws c.1)
    (hsz_last : (Finset.univ.filter fun B : ↑L3=>c7 B=6).card=1)
    (hw_last : (cS c7 6).card=3)
    (hdisj_sp : Disjoint (cS c7 ⟨splitNew,by omega⟩) (cS c7 6))
    (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (hout_d2 : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c7 6 then 5 else 6)
    (hasStar : Bool) (rowD : ℕ→ K7TRow) (ty : Fin 13→ ℕ)
    (hd3 : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4)
    (hsl : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c7 6 then 1 else 0)
    (hinC : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c7 ⟨c.1,by omega⟩)
    (hb4id_cond : (!(Nat.beq cb1 cb2))=true→ ∀ v∈Vact,
      ((rowD (ty v)).b4=1↔ v∈b₁)∧((rowD (ty v)).b4=2↔ v∈b₂))
    (hstar_card : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1) :
    ∀ r : ℕ,∑ v∈Vact,s7BA splitNew cb1 cb2 hasStar rowD r (ty v) ≤
      s7BB L3c splitNew cb1 cb2 I szs ws hasStar r:=by
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra h;push Not at h;have:=hrest3 b hbL h.1 h.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hI_le1 : I≤ 1:=hI ▸ hlin b₁ hb₁L b₂ hb₂L hne12
  let ws7f (c : ℕ) : ℕ:=if c < 6 then ws c else 3
  let szs7f (c : ℕ) : ℕ:=if c < 6 then szs c else 1
  have hwc7 : ∀ c : Fin 7,(cS c7 c).card=ws7f c.1:=fun c=>by
    dsimp only [ws7f]
    by_cases h6 : c.1 < 6
    · rw [if_pos h6];exact hws7 ⟨c.1,h6⟩
    · rw [if_neg h6]
      have hc6 : c=6:=Fin.ext (by omega)
      rw [hc6];exact hw_last
  have hsz7' : ∀ c : Fin 7,(Finset.univ.filter fun B : ↑L3=>c7 B=c).card=szs7f c.1:=fun c=>by
    dsimp only [szs7f]
    by_cases h6 : c.1 < 6
    · rw [if_pos h6];exact hsz7 ⟨c.1,h6⟩
    · rw [if_neg h6]
      have hc6 : c=6:=Fin.ext (by omega)
      rw [hc6];exact hsz_last
  have hin7 : ∀ v∈Vact,∀ c : Fin 7,s7I7 (rowD (ty v)) c.1=true↔ v∈cS c7 c:=by
    intro v hv c;unfold s7I7
    by_cases h6 : c.1 < 6
    · rw [if_pos (Nat.blt_eq.mpr h6)];exact hinC v hv ⟨c.1,h6⟩
    · rw [if_neg (fun h=>h6 (Nat.blt_eq.mp h))]
      have hc6 : c=6:=Fin.ext (by omega)
      rw [hc6,Nat.beq_eq,hsl v hv];split_ifs with hm <;> simp [hm]
  have hin7_dec : ∀ v∈Vact,∀ c : Fin 7,s7I7 (rowD (ty v)) c.1=decide (v∈cS c7 c):=fun v hv c=>by
    by_cases h : v∈cS c7 c
    · rw [(hin7 v hv c).mpr h,decide_eq_true h]
    · rw [decide_eq_false h];cases h' : s7I7 (rowD (ty v)) c.1;rfl;exact absurd ((hin7 v hv c).mp h') h
  have hd4_eq_ind : ∀ v : Fin 13,
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
        (if v∈b₁ then 1 else 0)+(if v∈b₂ then 1 else 0):=fun v=>by
    rw [hL4_eq];by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂ <;> simp [filter_insert,filter_singleton,h1,h2,hne12]
  have hd4_sum_all : ∑ v : Fin 13,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=8:=by
    simp only [hd4_eq_ind,sum_add_distrib,sum_boole,Nat.cast_id]
    have e1 : (Finset.univ.filter fun v : Fin 13=>v∈b₁)=b₁:=by ext v;simp
    have e2 : (Finset.univ.filter fun v : Fin 13=>v∈b₂)=b₂:=by ext v;simp
    rw [e1,e2,hb₁4,hb₂4]
  have hd3_sum_all : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=3*L3c+2:=by
    have hswap : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      simp only [card_filter];rw [sum_comm]
      refine sum_congr rfl fun b _=>?_;rw [sum_boole,Nat.cast_id];congr 1;ext v;simp
    rw [hswap]
    have hb₁3 : b₁∈L3:=(mem_L3_iff__d2 hL3_def).mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=(mem_L3_iff__d2 hL3_def).mpr ⟨hb₂L,by omega⟩
    have hpt : ∀ b∈L3,b.card=3+(if b=b₁ then 1 else 0)+(if b=b₂ then 1 else 0):=fun b hb=>by
      have hbm:=(mem_L3_iff__d2 hL3_def).mp hb
      by_cases h1 : b=b₁;subst h1;simp [hb₁4,hne12]
      by_cases h2 : b=b₂;subst h2;simp [hb₂4,Ne.symm hne12]
      have:=hrest3 b hbm.1 h1 h2;simp [h1,h2];omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hb₁3,
        sum_ite_eq',if_pos hb₂3,hL3c];omega
  have hd2_formula : ∀ v : Fin 13,
      (L.filter fun e=>e.card=2∧v∈e).card +
        2*(L3.filter fun b=>v∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=fun v=>by
    have h12:=degI12 L hsize hlin hcov hb4 v;rw [← hL3_def] at h12;omega
  have hVact_le13I : Vact.card+I≤ 13:=by
    have hdis:=card_union_of_disjoint hVact_disj
    have hle13 : (Vact∪(b₁∩b₂)).card≤ 13:=(card_le_card (subset_univ _)).trans (by simp)
    omega
  have hshared_d3 : ∀ v∈b₁∩b₂,2≤ (L3.filter fun b=>v∈b).card:=fun v hv=>by
    have hb₁3 : b₁∈L3:=(mem_L3_iff__d2 hL3_def).mpr ⟨hb₁L,by omega⟩
    have hb₂3 : b₂∈L3:=(mem_L3_iff__d2 hL3_def).mpr ⟨hb₂L,by omega⟩
    have hsub : ({b₁,b₂} : Finset B13)⊆L3.filter (fun b=>v∈b):=fun b hb=>by
      rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hb₁3,(mem_inter.mp hv).1⟩
      · rw [mem_singleton.mp hb2];exact mem_filter.mpr ⟨hb₂3,(mem_inter.mp hv).2⟩
    calc 2=({b₁,b₂} : Finset B13).card:=(card_pair hne12).symm
      _≤ _:=card_le_card hsub
  have hshared_d4 : ∀ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2:=fun v hv=>by
    rw [hd4_eq_ind v,if_pos (mem_inter.mp hv).1,if_pos (mem_inter.mp hv).2]
  have hout_card : (Finset.univ \ (b₁∪b₂)).card=5+I:=by
    have hun:=card_union_add_card_inter b₁ b₂;rw [hb₁4,hb₂4,hI] at hun
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  intro r
  unfold s7BA s7BB s7AN s7BN
  dsimp only
  by_cases hr9 : r < 9
  · simp only [Nat.blt_eq,hr9,↓reduceIte]
    interval_cases r
    · simp only [Nat.cast_one,Nat.cast_zero,sub_zero,sum_const,nsmul_eq_mul,mul_one];omega
    · simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowD (ty v)).d3 : ℤ)=((∑ v∈Vact,(L3.filter fun b=>v∈b).card : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [hd3 v hv]
      have h2 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card+∑ v∈b₁∩b₂,(L3.filter fun b=>v∈b).card≤ 3*L3c+2:=by
        rw [← sum_union hVact_disj,← hd3_sum_all];exact sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : 2*I≤ ∑ v∈b₁∩b₂,(L3.filter fun b=>v∈b).card:=by
        calc 2*I=∑ _v∈b₁∩b₂,2:=by rw [sum_const,smul_eq_mul,hI,mul_comm]
          _≤ _:=sum_le_sum hshared_d3
      rw [h1];omega
    · simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowD (ty v)).d4 : ℤ)=((∑ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [hd4 v hv]
      have h2 : ∑ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card +
          ∑ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ 8:=by
        rw [← sum_union hVact_disj,← hd4_sum_all];exact sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : ∑ v∈b₁∩b₂,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2*I:=by
        rw [sum_congr rfl hshared_d4,sum_const,smul_eq_mul,hI,mul_comm]
      rw [h1];omega
    · have h1 : ∑ v∈Vact,((5 : ℤ) - ((rowD (ty v)).d3 : ℤ)) =
          ((∑ v∈Vact,(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_;rw [← hd3 v hv];have:=hd3_le5 v;omega
      have h2 : ∑ v∈Vact,(5 - (L3.filter fun b=>v∈b).card)≤ ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card) :=
        sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
      have h3 : ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card)+∑ v : Fin 13,(L3.filter fun b=>v∈b).card=65:=by
        rw [← sum_add_distrib]
        have : ∑ v : Fin 13,(5 - (L3.filter fun b=>v∈b).card+(L3.filter fun b=>v∈b).card)=∑ _v : Fin 13,5 :=
          sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
        rw [this,sum_const,card_univ,Fintype.card_fin];decide
      simp only [Nat.cast_ofNat];rw [h1];omega
    · have h1 : ∑ v∈Vact,((1 : ℤ) - ((rowD (ty v)).d4 : ℤ))=((Vact.filter fun v=>v∉b₁∪b₂).card : ℤ):=by
        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hdis : v∉b₁∩b₂:=disjoint_left.mp hVact_disj hv
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v)
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
        · exact absurd (mem_inter.mpr ⟨h1,h2⟩) hdis
        · simp [h1,h2] at hd4v ⊢;omega
        · simp [h1,h2] at hd4v ⊢;omega
        · simp [h1,h2] at hd4v ⊢;omega
      have hle:=(card_le_card (show Vact.filter (fun v=>v∉b₁∪b₂)⊆Finset.univ \ (b₁∪b₂) from
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)).trans (le_of_eq hout_card)
      simp only [Nat.cast_one,Nat.cast_zero,sub_zero];rw [h1];omega
    ·
      simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowD (ty v)).sl : ℤ)=((Vact.filter fun v=>v∈cS c7 6).card : ℤ):=by
        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>congrArg Nat.cast (hsl v hv)
      have hle:=(card_le_card (show Vact.filter (fun v=>v∈cS c7 6)⊆cS c7 6 from
        fun _ hv=>(mem_filter.mp hv).2)).trans (le_of_eq hw_last)
      rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
          ((Vact.filter fun v=>v∉b₁∪b₂).card : ℤ):=by
        rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v)
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂ <;> simp [Nat.beq_eq,hd4v,h1,h2]
      have hle:=(card_le_card (show Vact.filter (fun v=>v∉b₁∪b₂)⊆Finset.univ \ (b₁∪b₂) from
        fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)).trans (le_of_eq hout_card)
      change ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ ((5+I : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
      rw [h1];omega
    ·
      have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) =
          ((∑ v∈Vact.filter (fun v=>v∉b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum,sum_filter];refine sum_congr rfl fun v hv=>?_
        have hd4v:=(hd4 v hv).symm.trans (hd4_eq_ind v);have h5:=hd3_le5 v
        by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · simp [Nat.beq_eq,hd4v,h1,h2]
        · have hbeq0 : Nat.beq (rowD (ty v)).d4 0=true:=by simp [Nat.beq_eq,hd4v,h1,h2]
          have hnotu : v∉b₁∪b₂:=by simp [mem_union,h1,h2]
          rw [if_pos hbeq0,if_pos hnotu,← hd3 v hv];dsimp only;omega
      have hle_out : ∑ v∈Vact.filter (fun v=>v∉b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) ≤
          ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) :=
        sum_le_sum_of_subset fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have hout_sum_eq : ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card) +
          ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card=5*(5+I):=by
        rw [← sum_add_distrib]
        have : ∑ v∈Finset.univ \ (b₁∪b₂),(5 - (L3.filter fun b=>v∈b).card+(L3.filter fun b=>v∈b).card) =
            ∑ _v∈Finset.univ \ (b₁∪b₂),5:=sum_congr rfl fun v _=>by have:=hd3_le5 v;omega
        rw [this,sum_const,smul_eq_mul,hout_card,mul_comm]
      have hout_d3_ge : s7MOD szs ws≤ ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card:=by
        have hswap : ∑ v∈Finset.univ \ (b₁∪b₂),(L3.filter fun b=>v∈b).card=∑ b∈L3,(b \ (b₁∪b₂)).card:=by
          simp only [card_filter];rw [sum_comm];refine sum_congr rfl fun b _=>?_
          rw [sum_boole,Nat.cast_id];congr 1;ext v;simp only [mem_filter,mem_sdiff,mem_univ,true_and,and_comm]
        rw [hswap]
        have hfib : ∑ b∈L3,(b \ (b₁∪b₂)).card =
            ∑ c : Fin 7,∑ B∈Finset.univ.filter (fun B : ↑L3=>c7 B=c),(B.1 \ (b₁∪b₂)).card:=by
          rw [← sum_coe_sort L3]
          exact (Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ : Finset (↑L3))) (t:=Finset.univ)
            (g:=c7) (f:=fun B : ↑L3=>(B.1 \ (b₁∪b₂)).card) (fun _ _=>mem_univ _)).symm
        rw [hfib,Fin.sum_univ_castSucc]
        unfold s7MOD;rw [sNEq]
        have h6_ge : 1≤ ∑ B∈Finset.univ.filter (fun B : ↑L3=>c7 B=6),(B.1 \ (b₁∪b₂)).card:=by
          obtain ⟨B6,hB6m⟩:=card_pos.mp (by rw [hsz_last];decide : 0 < (Finset.univ.filter fun B : ↑L3=>c7 B=6).card)
          have hB6c : c7 B6=6:=(mem_filter.mp hB6m).2
          have hB6ne1 : B6.1≠b₁:=fun h=>by
            obtain ⟨h1,hc1⟩:=hb₁c;have : (6 : Fin 7)=⟨cb1,by omega⟩:=hB6c.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc1)
            have:=congrArg Fin.val this;dsimp at this;omega
          have hB6ne2 : B6.1≠b₂:=fun h=>by
            obtain ⟨h2,hc2⟩:=hb₂c;have : (6 : Fin 7)=⟨cb2,by omega⟩:=hB6c.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc2)
            have:=congrArg Fin.val this;dsimp at this;omega
          have hB63 : 3≤ B6.1.card:=((mem_L3_iff__d2 hL3_def).mp B6.2).2
          have hBL:=((mem_L3_iff__d2 hL3_def).mp B6.2).1
          have hi1:=hlin B6.1 hBL b₁ hb₁L hB6ne1;have hi2:=hlin B6.1 hBL b₂ hb₂L hB6ne2
          have hun : (B6.1∩(b₁∪b₂)).card≤ 2:=by rw [inter_union_distrib_left];exact (card_union_le _ _).trans (by omega)
          have hsd:=card_sdiff_add_card_inter B6.1 (b₁∪b₂)
          calc 1≤ (B6.1 \ (b₁∪b₂)).card:=by omega
            _≤ _:=single_le_sum (f:=fun B : ↑L3=>(B.1 \ (b₁∪b₂)).card) (fun _ _=>Nat.zero_le _) hB6m
        have h05_ge : ∑ c : Fin 6,(szs c.1 - (ws c.1 - 3*szs c.1))*(1+(ws c.1 - 3*szs c.1)) ≤
            ∑ c : Fin 6,∑ B∈Finset.univ.filter (fun B : ↑L3=>c7 B=c.castSucc),(B.1 \ (b₁∪b₂)).card:=by
          refine sum_le_sum fun c _=>?_
          let cls:=Finset.univ.filter fun B : ↑L3=>c7 B=c.castSucc
          let cls3:=cls.filter fun B : ↑L3=>B.1.card=3
          let cls4:=cls.filter fun B : ↑L3=>B.1.card=4
          have h34_disj : Disjoint cls3 cls4:=disjoint_left.mpr fun B h3 h4=>by
            have:=(mem_filter.mp h3).2;have:=(mem_filter.mp h4).2;omega
          have h34_eq : cls=cls3∪cls4:=by
            ext B;simp only [cls3,cls4,mem_union,mem_filter];constructor
            · intro hB;have hBL:=(mem_L3_iff__d2 hL3_def).mp B.2
              by_cases h1 : B.1=b₁;right;exact ⟨hB,h1 ▸ hb₁4⟩
              by_cases h2 : B.1=b₂;right;exact ⟨hB,h2 ▸ hb₂4⟩
              left;exact ⟨hB,by have:=hrest3 B.1 hBL.1 h1 h2;omega⟩
            · rintro (⟨hB,_⟩ | ⟨hB,_⟩) <;> exact hB
          have hsz_split : cls3.card+cls4.card=szs c.1:=by
            rw [← card_union_of_disjoint h34_disj,← h34_eq];exact hsz7 c
          have hwt_split : 3*cls3.card+4*cls4.card=ws c.1:=by
            have hw : ∑ B∈cls,B.1.card=ws c.1:=(colorSupp_card_eq_sum7 c7 hc7 c.castSucc).symm.trans (hws7 c)
            rw [h34_eq,sum_union h34_disj] at hw
            have s3 : ∑ B∈cls3,B.1.card=3*cls3.card:=by
              rw [sum_congr rfl fun B hB=>(mem_filter.mp hB).2,sum_const,smul_eq_mul,mul_comm]
            have s4 : ∑ B∈cls4,B.1.card=4*cls4.card:=by
              rw [sum_congr rfl fun B hB=>(mem_filter.mp hB).2,sum_const,smul_eq_mul,mul_comm]
            omega
          have hn4c_eq : ws c.1 - 3*szs c.1=cls4.card:=by omega
          have hn3c_eq : szs c.1 - (ws c.1 - 3*szs c.1)=cls3.card:=by omega
          rw [hn3c_eq,hn4c_eq]
          have hB_ge : ∀ B∈cls3,1+cls4.card≤ (B.1 \ (b₁∪b₂)).card:=by
            intro B hB
            have hBcls : c7 B=c.castSucc:=(mem_filter.mp (mem_filter.mp hB).1).2
            have hB3 : B.1.card=3:=(mem_filter.mp hB).2
            have hBL : B.1∈L:=((mem_L3_iff__d2 hL3_def).mp B.2).1
            have hBne1 : B.1≠b₁:=fun h=>by rw [h,hb₁4] at hB3;omega
            have hBne2 : B.1≠b₂:=fun h=>by rw [h,hb₂4] at hB3;omega
            obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
            have hi1 : (B.1∩b₁).card≤ if c7 ⟨b₁,h1⟩=c.castSucc then 0 else 1:=by
              split_ifs with he
              · have hdis : B.1∩b₁=∅:=by
                  by_contra hne;exact hc7 B ⟨b₁,h1⟩ (fun h=>hBne1 (congrArg Subtype.val h))
                    (Finset.nonempty_iff_ne_empty.mpr hne) (hBcls.trans he.symm)
                rw [hdis,card_empty]
              · exact hlin B.1 hBL b₁ hb₁L hBne1
            have hi2 : (B.1∩b₂).card≤ if c7 ⟨b₂,h2⟩=c.castSucc then 0 else 1:=by
              split_ifs with he
              · have hdis : B.1∩b₂=∅:=by
                  by_contra hne;exact hc7 B ⟨b₂,h2⟩ (fun h=>hBne2 (congrArg Subtype.val h))
                    (Finset.nonempty_iff_ne_empty.mpr hne) (hBcls.trans he.symm)
                rw [hdis,card_empty]
              · exact hlin B.1 hBL b₂ hb₂L hBne2
            have hcls4_eq : cls4.card=(if c7 ⟨b₁,h1⟩=c.castSucc then 1 else 0) +
                (if c7 ⟨b₂,h2⟩=c.castSucc then 1 else 0):=by
              have heq4 : cls4=(if c7 ⟨b₁,h1⟩=c.castSucc then ({⟨b₁,h1⟩} : Finset (↑L3)) else ∅) ∪
                  (if c7 ⟨b₂,h2⟩=c.castSucc then ({⟨b₂,h2⟩} : Finset (↑L3)) else ∅):=by
                ext X;simp only [cls4,cls,mem_filter,mem_univ,true_and,mem_union];constructor
                · rintro ⟨hXc,hX4⟩;have hXL:=((mem_L3_iff__d2 hL3_def).mp X.2).1
                  by_cases hX1 : X.1=b₁;· left;have : X=⟨b₁,h1⟩:=Subtype.ext hX1;subst this;simp [hXc]
                  · by_cases hX2 : X.1=b₂;· right;have : X=⟨b₂,h2⟩:=Subtype.ext hX2;subst this;simp [hXc]
                    · have:=hrest3 X.1 hXL hX1 hX2;omega
                · intro h;rcases h with h | h
                  · split_ifs at h with he
                    · rw [mem_singleton.mp h];exact ⟨he,hb₁4⟩
                    · exact absurd h (notMem_empty _)
                  · split_ifs at h with he
                    · rw [mem_singleton.mp h];exact ⟨he,hb₂4⟩
                    · exact absurd h (notMem_empty _)
              rw [heq4]
              by_cases he1 : c7 ⟨b₁,h1⟩=c.castSucc <;> by_cases he2 : c7 ⟨b₂,h2⟩=c.castSucc
              · simp [he1,he2,Subtype.ext_iff,hne12]
              · simp [he1,he2]
              · simp [he1,he2]
              · simp [he1,he2]
            have hinter_le : (B.1∩(b₁∪b₂)).card≤ (B.1∩b₁).card+(B.1∩b₂).card:=by
              rw [inter_union_distrib_left];exact card_union_le _ _
            have hsdiff:=card_sdiff_add_card_inter B.1 (b₁∪b₂)
            split_ifs at hi1 hi2 hcls4_eq <;> omega
          calc cls3.card*(1+cls4.card)=∑ _B∈cls3,(1+cls4.card):=by rw [sum_const,smul_eq_mul]
            _≤ ∑ B∈cls3,(B.1 \ (b₁∪b₂)).card:=sum_le_sum hB_ge
            _≤ ∑ B∈cls,(B.1 \ (b₁∪b₂)).card:=sum_le_sum_of_subset (filter_subset _ _)
        have h6_ge' : 1≤ ∑ B∈Finset.univ.filter (fun B : ↑L3=>c7 B=Fin.last 6),(B.1 \ (b₁∪b₂)).card:=h6_ge
        change (∑ i : Fin 6,(szs i.1 - (ws i.1 - 3*szs i.1))*(1+(ws i.1 - 3*szs i.1)))+1≤ _
        omega
      change ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℤ) -
            ((if Nat.beq (rowD (ty v)).d4 0 then (5,(rowD (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
          ((5*(5+I) : ℕ) : ℤ) - ((s7MOD szs ws : ℕ) : ℤ)
      rw [h1];omega
    ·
      change ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - ((5+(rowD (ty v)).sl : ℕ) : ℤ)) ≤
          ((6*L3c : ℕ) : ℤ) - ((56+I : ℕ) : ℤ)
      have hV : ∑ v∈Vact,(((2*(rowD (ty v)).d3+(rowD (ty v)).d4 : ℕ) : ℤ) - ((5+(rowD (ty v)).sl : ℕ) : ℤ)) =
          ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ)) :=
        sum_congr rfl fun v hv=>by rw [hd3 v hv,hd4 v hv,hsl v hv]
      rw [hV]
      have htot : ∑ v : Fin 13,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ))=(6*(L3c : ℤ)) - 56:=by
        rw [sum_sub_distrib]
        have hs1 : ∑ v : Fin 13,(2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)=6*L3c+12:=by
          rw [sum_add_distrib,← mul_sum,hd3_sum_all,hd4_sum_all];omega
        have hs2 : ∑ v : Fin 13,(5+if v∈cS c7 6 then 1 else 0)=68:=by
          rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_boole,Nat.cast_id]
          have h6 : (Finset.univ.filter fun v : Fin 13=>v∈cS c7 6)=cS c7 6:=by ext v;simp
          rw [h6,hw_last];rfl
        rw [← Nat.cast_sum,← Nat.cast_sum,hs1,hs2];push_cast;ring
      have hcompl : ∑ v∈Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ)) +
          ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
            ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ))=(6*(L3c : ℤ)) - 56:=by
        rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ Vact),htot]
      have hge_I : (I : ℤ)≤ ∑ v∈Finset.univ \ Vact,(((2*(L3.filter fun b=>v∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
          ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ)):=by
        have hterm : ∀ v∈Finset.univ \ Vact,
            (if v∈b₁∩b₂ then (1 : ℤ) else 0) ≤
              (((2*(L3.filter fun b=>v∈b).card +
                ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card : ℕ) : ℤ) -
                ((5+(if v∈cS c7 6 then 1 else 0) : ℕ) : ℤ)):=by
          intro v hv;have hv_nV : v∉Vact:=(mem_sdiff.mp hv).2
          by_cases hsh : v∈b₁∩b₂
          · rw [if_pos hsh];have hd3v:=hshared_d3 v hsh;have hd4v:=hshared_d4 v hsh
            by_cases hv6 : v∈cS c7 6
            · obtain ⟨B6,hB6c,hvB6⟩:=mcS.mp hv6
              obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
              have hB6_ne1 : B6.1≠b₁:=fun h=>by
                have : (6 : Fin 7)=⟨cb1,by omega⟩:=hB6c.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc1)
                have:=congrArg Fin.val this;dsimp at this;omega
              have hB6_ne2 : B6.1≠b₂:=fun h=>by
                have : (6 : Fin 7)=⟨cb2,by omega⟩:=hB6c.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc2)
                have:=congrArg Fin.val this;dsimp at this;omega
              have hsub3 : ({b₁,b₂,B6.1} : Finset B13)⊆L3.filter (fun b=>v∈b):=fun b hb=>by
                rcases mem_insert.mp hb with rfl | hb'
                · exact mem_filter.mpr ⟨h1,(mem_inter.mp hsh).1⟩
                · rcases mem_insert.mp hb' with rfl | hb''
                  · exact mem_filter.mpr ⟨h2,(mem_inter.mp hsh).2⟩
                  · rw [mem_singleton.mp hb''];exact mem_filter.mpr ⟨B6.2,hvB6⟩
              have hc3_ge : 3≤ (L3.filter fun b=>v∈b).card:=by
                have hc3e : ({b₁,b₂,B6.1} : Finset B13).card=3:=by
                  rw [card_insert_of_notMem (by simp [hne12,hB6_ne1.symm]),card_pair hB6_ne2.symm]
                exact hc3e ▸ card_le_card hsub3
              rw [if_pos hv6];omega
            · rw [if_neg hv6];omega
          · rw [if_neg hsh];have h12:=hd2_formula v;have ho:=hout_d2 v hv_nV
            split_ifs at ho ⊢ <;> omega
        have hsub : b₁∩b₂⊆Finset.univ \ Vact:=fun v hv =>
          mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hVact_disj hv⟩
        calc (I : ℤ)=((b₁∩b₂).card : ℤ):=by rw [hI]
          _=∑ v∈Finset.univ \ Vact,(if v∈b₁∩b₂ then (1 : ℤ) else 0):=by
              rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub]
          _≤ _:=sum_le_sum hterm
      push_cast at hcompl hge_I ⊢;linarith
  · simp only [Nat.blt_eq,hr9,↓reduceIte]
    by_cases hr23 : r < 23
    · simp only [Nat.blt_eq,hr23,↓reduceIte]
      let cf : Fin 7:=⟨(r - 9) / 2,by omega⟩
      by_cases hsub0 : (r - 9) % 2=0
      · simp only [Nat.beq_eq,hsub0,↓reduceIte]
        have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
              ((if s7I7 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
            ((Vact.filter fun v=>v∈cS c7 cf).card : ℤ):=by
          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
          have b1:=hin7_dec v hv cf;by_cases hc : v∈cS c7 cf <;> simp [b1,hc]
        have hcard_le : (Vact.filter fun v=>v∈cS c7 cf).card +
            (if (!Nat.beq cb1 cb2)&&(Nat.beq cf.1 cb1||Nat.beq cf.1 cb2) then I else 0)≤ ws7f cf.1:=by
          split_ifs with hsp
          · simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hsp
            have hsh_sub : b₁∩b₂⊆cS c7 cf:=fun v hv=>by
              rcases hsp.2 with h1 | h2
              · obtain ⟨hb1,hc1⟩:=hb₁c;exact mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (Fin.ext h1.symm),(mem_inter.mp hv).1⟩
              · obtain ⟨hb2,hc2⟩:=hb₂c;exact mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (Fin.ext h2.symm),(mem_inter.mp hv).2⟩
            have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈cS c7 cf) Vact) hVact_disj
            have hc : ((Vact.filter fun v=>v∈cS c7 cf)∪(b₁∩b₂)).card≤ (cS c7 cf).card :=
              card_le_card (union_subset (fun _ hv=>(mem_filter.mp hv).2) hsh_sub)
            rw [card_union_of_disjoint hdis,hI,hwc7 cf] at hc;exact hc
          · have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c7 cf)⊆cS c7 cf from fun _ hv=>(mem_filter.mp hv).2)
            rw [hwc7 cf] at hc;omega
        change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
              ((if s7I7 (rowD (ty v)) cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
            (ws7f cf.1 : ℤ) - ((if (!Nat.beq cb1 cb2)&&(Nat.beq cf.1 cb1||Nat.beq cf.1 cb2) then I else 0 : ℕ) : ℤ)
        rw [h1];omega
      · simp only [Nat.beq_eq,hsub0,↓reduceIte]
        have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℤ) -
              ((if s7I7 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℤ)) =
            ((Vact.filter fun v=>v∉cS c7 cf).card : ℤ):=by
          rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
          have b1:=hin7_dec v hv cf;by_cases hc : v∈cS c7 cf <;> simp [b1,hc]
        have hc:=card_le_card (show Vact.filter (fun v=>v∉cS c7 cf)⊆Finset.univ \ cS c7 cf from
          fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
        rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hwc7 cf] at hc
        have hle13 : ws7f cf.1≤ 13:=by rw [← hwc7 cf];exact (card_le_card (subset_univ _)).trans (by simp)
        change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℤ) -
              ((if s7I7 (rowD (ty v)) cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℤ))≤ ((13 : ℕ) : ℤ) - (ws7f cf.1 : ℤ)
        rw [h1];omega
    · simp only [Nat.blt_eq,hr23,↓reduceIte]
      by_cases hr65 : r < 65
      · simp only [Nat.blt_eq,hr65,↓reduceIte]
        let p:=(r - 23) / 2
        have hp : p < 21:=by omega
        have hplt : (k7Pair p).1 < (k7Pair p).2∧(k7Pair p).2 < 7:=by
          revert hp;generalize p=q;intro hq;interval_cases q <;> decide
        let c1 : Fin 7:=⟨(k7Pair p).1,by omega⟩
        let c2 : Fin 7:=⟨(k7Pair p).2,hplt.2⟩
        have hc12 : c1≠c2:=fun h=>by have:=congrArg Fin.val h;dsimp [c1,c2] at this;omega
        have hinter_le : (cS c7 c1∩cS c7 c2).card ≤
            if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then 0 else szs7f c1.1*szs7f c2.1:=by
          split_ifs with hds
          · simp only [Bool.and_eq_true,Nat.beq_eq] at hds
            have he1 : c1=⟨splitNew,by omega⟩:=Fin.ext hds.1
            have he2 : c2=6:=Fin.ext hds.2
            rw [he1,he2,Finset.disjoint_iff_inter_eq_empty.mp hdisj_sp,card_empty]
          · rw [← hsz7' c1,← hsz7' c2];exact card_colorSupp_inter_le7 hL3_def hlin c7 c1 c2 hc12
        by_cases hsub0 : (r - 23) % 2=0
        · simp only [Nat.beq_eq,hsub0,↓reduceIte]
          have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                ((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
              ((Vact.filter fun v=>v∈cS c7 c1∧v∈cS c7 c2).card : ℤ):=by
            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
            have b1:=hin7_dec v hv c1;have b2:=hin7_dec v hv c2
            by_cases h1v : v∈cS c7 c1 <;> by_cases h2v : v∈cS c7 c2 <;> simp [b1,b2,h1v,h2v]
          by_cases hds : (Nat.beq c1.1 splitNew&&Nat.beq c2.1 6)=true
          · rw [if_pos hds] at hinter_le
            have hle:=(card_le_card (show Vact.filter (fun v=>v∈cS c7 c1∧v∈cS c7 c2) ⊆
                cS c7 c1∩cS c7 c2 from fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2)).trans hinter_le
            change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                  ((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                (((if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then (0,0) else (szs7f c1.1*szs7f c2.1,
                  if (!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 cb2 then I else 0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                (((if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then (0,0) else (szs7f c1.1*szs7f c2.1,
                  if (!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 cb2 then I else 0) : ℕ × ℕ).2 : ℕ) : ℤ)
            rw [h1,if_pos hds];dsimp only;omega
          · rw [if_neg hds] at hinter_le
            have hle : (Vact.filter fun v=>v∈cS c7 c1∧v∈cS c7 c2).card +
                (if (!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 cb2 then I else 0)≤ szs7f c1.1*szs7f c2.1:=by
              split_ifs with hsp
              · simp only [Bool.and_eq_true,Nat.beq_eq] at hsp
                obtain ⟨hb1,hc1⟩:=hb₁c;obtain ⟨hb2,hc2⟩:=hb₂c
                have hsh_sub : b₁∩b₂⊆cS c7 c1∩cS c7 c2:=fun v hv =>
                  mem_inter.mpr ⟨mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (Fin.ext hsp.1.2.symm),(mem_inter.mp hv).1⟩,
                                 mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (Fin.ext hsp.2.symm),(mem_inter.mp hv).2⟩⟩
                have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈cS c7 c1∧v∈cS c7 c2) Vact) hVact_disj
                have hc : ((Vact.filter fun v=>v∈cS c7 c1∧v∈cS c7 c2)∪(b₁∩b₂)).card≤ szs7f c1.1*szs7f c2.1 :=
                  (card_le_card (union_subset (fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2) hsh_sub)).trans hinter_le
                rw [card_union_of_disjoint hdis,hI] at hc;exact hc
              · exact (card_le_card (show Vact.filter (fun v=>v∈cS c7 c1∧v∈cS c7 c2) ⊆
                  cS c7 c1∩cS c7 c2 from fun _ hv=>mem_inter.mpr (mem_filter.mp hv).2)).trans (by omega)
            change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                  ((if s7I7 (rowD (ty v)) c1.1&&s7I7 (rowD (ty v)) c2.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
                (((if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then (0,0) else (szs7f c1.1*szs7f c2.1,
                  if (!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 cb2 then I else 0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                (((if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then (0,0) else (szs7f c1.1*szs7f c2.1,
                  if (!Nat.beq cb1 cb2)&&Nat.beq c1.1 cb1&&Nat.beq c2.1 cb2 then I else 0) : ℕ × ℕ).2 : ℕ) : ℤ)
            rw [h1,if_neg hds];dsimp only;omega
        · simp only [Nat.beq_eq,hsub0,↓reduceIte]
          have h1 : ∑ v∈Vact,(((if (!s7I7 (rowD (ty v)) c1.1)&&(!s7I7 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                ((if (!s7I7 (rowD (ty v)) c1.1)&&(!s7I7 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
              ((Vact.filter fun v=>v∉cS c7 c1∧v∉cS c7 c2).card : ℤ):=by
            rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
            have b1:=hin7_dec v hv c1;have b2:=hin7_dec v hv c2
            by_cases h1v : v∈cS c7 c1 <;> by_cases h2v : v∈cS c7 c2 <;> simp [b1,b2,h1v,h2v]
          have hc:=card_le_card (show Vact.filter (fun v=>v∉cS c7 c1∧v∉cS c7 c2) ⊆
              Finset.univ \ (cS c7 c1∪cS c7 c2) from fun v hv =>
              mem_sdiff.mpr ⟨mem_univ _,by simp [mem_union,(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩)
          have hun:=card_union_add_card_inter (cS c7 c1) (cS c7 c2)
          rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin] at hc
          rw [hwc7 c1,hwc7 c2] at hun
          have hle13 : (cS c7 c1∪cS c7 c2).card≤ 13:=(card_le_card (subset_univ _)).trans (by simp)
          change ∑ v∈Vact,(((if (!s7I7 (rowD (ty v)) c1.1)&&(!s7I7 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                ((if (!s7I7 (rowD (ty v)) c1.1)&&(!s7I7 (rowD (ty v)) c2.1) then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) ≤
              ((13+(if Nat.beq c1.1 splitNew&&Nat.beq c2.1 6 then 0 else szs7f c1.1*szs7f c2.1) : ℕ) : ℤ) -
              ((ws7f c1.1+ws7f c2.1 : ℕ) : ℤ)
          rw [h1];omega
      · simp only [Nat.blt_eq,hr65,↓reduceIte]
        by_cases hr83 : r < 83
        · simp only [Nat.blt_eq,hr83,↓reduceIte]
          by_cases hsp : (!Nat.beq cb1 cb2)=true
          · have hb4id:=hb4id_cond hsp
            have hcb1_ne_cb2 : cb1≠cb2:=fun h=>by rw [Nat.beq_eq.mpr h] at hsp;exact absurd hsp (by decide)
            have hb1_dec : ∀ v∈Vact,Nat.beq (rowD (ty v)).b4 1=decide (v∈b₁):=fun v hv=>by
              by_cases hm : v∈b₁
              · rw [Nat.beq_eq.mpr ((hb4id v hv).1.mpr hm),decide_eq_true hm]
              · rw [decide_eq_false hm];cases h : Nat.beq (rowD (ty v)).b4 1;rfl;exact absurd ((hb4id v hv).1.mp (Nat.beq_eq.mp h)) hm
            have hb2_dec : ∀ v∈Vact,Nat.beq (rowD (ty v)).b4 2=decide (v∈b₂):=fun v hv=>by
              by_cases hm : v∈b₂
              · rw [Nat.beq_eq.mpr ((hb4id v hv).2.mpr hm),decide_eq_true hm]
              · rw [decide_eq_false hm];cases h : Nat.beq (rowD (ty v)).b4 2;rfl;exact absurd ((hb4id v hv).2.mp (Nat.beq_eq.mp h)) hm
            simp only [hsp,Bool.not_true,Bool.false_eq_true,↓reduceIte]
            by_cases hr69 : r < 69
            · simp only [Nat.blt_eq,hr69,↓reduceIte]
              have hrc : r - 65=0∨r - 65=1∨r - 65=2∨r - 65=3:=by omega
              rcases hrc with hs | hs | hs | hs <;> simp only [hs]
              · have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∈b₁).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have h:=hb1_dec v hv;by_cases hm : v∈b₁ <;> simp [h,hm]
                have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈b₁) Vact) hVact_disj
                have hc : ((Vact.filter fun v=>v∈b₁)∪(b₁∩b₂)).card≤ b₁.card :=
                  card_le_card (union_subset (fun _ hv=>(mem_filter.mp hv).2) inter_subset_left)
                rw [card_union_of_disjoint hdis,hI,hb₁4] at hc;rw [h1];omega
              · have h1 : ∑ v∈Vact,(((if Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∈b₂).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have h:=hb2_dec v hv;by_cases hm : v∈b₂ <;> simp [h,hm]
                have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈b₂) Vact) hVact_disj
                have hc : ((Vact.filter fun v=>v∈b₂)∪(b₁∩b₂)).card≤ b₂.card :=
                  card_le_card (union_subset (fun _ hv=>(mem_filter.mp hv).2) inter_subset_right)
                rw [card_union_of_disjoint hdis,hI,hb₂4] at hc;rw [h1];omega
              · have h1 : ∑ v∈Vact,(((if !Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if !Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∉b₁).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have h:=hb1_dec v hv;by_cases hm : v∈b₁ <;> simp [h,hm]
                have hc:=card_le_card (show Vact.filter (fun v=>v∉b₁)⊆Finset.univ \ b₁ from
                  fun _ hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
                rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hb₁4] at hc
                rw [h1];simp only [Nat.cast_zero,sub_zero];omega
              · have h1 : ∑ v∈Vact,(((if !Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if !Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))=((Vact.filter fun v=>v∉b₂).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                  have h:=hb2_dec v hv;by_cases hm : v∈b₂ <;> simp [h,hm]
                have hc:=card_le_card (show Vact.filter (fun v=>v∉b₂)⊆Finset.univ \ b₂ from
                  fun _ hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
                rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hb₂4] at hc
                rw [h1];simp only [Nat.cast_zero,sub_zero];omega
            · simp only [Nat.blt_eq,hr69,↓reduceIte]
              let cf : Fin 7:=⟨(r - 69) / 2,by omega⟩
              have hb₁_inter_le : cf.1≠cb1→ (b₁∩cS c7 cf).card≤ szs7f cf.1:=fun hne=>by
                rw [← hsz7' cf]
                refine card_block_inter_colorSupp_le7 hL3_def hlin c7 b₁ hb₁L cf fun B hBc heq=>?_
                obtain ⟨h1,hc1⟩:=hb₁c
                have : cf=⟨cb1,by omega⟩:=hBc.symm.trans ((congrArg c7 (Subtype.ext heq)).trans hc1)
                exact hne (congrArg Fin.val this)
              have hb₂_inter_le : cf.1≠cb2→ (b₂∩cS c7 cf).card≤ szs7f cf.1:=fun hne=>by
                rw [← hsz7' cf]
                refine card_block_inter_colorSupp_le7 hL3_def hlin c7 b₂ hb₂L cf fun B hBc heq=>?_
                obtain ⟨h2,hc2⟩:=hb₂c
                have : cf=⟨cb2,by omega⟩:=hBc.symm.trans ((congrArg c7 (Subtype.ext heq)).trans hc2)
                exact hne (congrArg Fin.val this)
              by_cases hc1e : cf.1=cb1
              · have hc1' : (r - 69) / 2=cb1:=hc1e
                have hbc1 : Nat.beq ((r - 69) / 2) cb1=true:=Nat.beq_eq.mpr hc1e
                simp only [if_pos hc1',if_pos hbc1]
                by_cases hsub0 : (r - 69) % 2=0
                · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                  have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                        ((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                      ((Vact.filter fun v=>v∈cS c7 cf∧v∉b₁).card : ℤ):=by
                    rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                    have b1:=hin7_dec v hv cf;have h4:=hb1_dec v hv
                    by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                  obtain ⟨hb1,hc1⟩:=hb₁c
                  have hb1_sub : b₁⊆cS c7 cf:=fun v hv=>mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (Fin.ext hc1e.symm),hv⟩
                  have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c7 cf∧v∉b₁)⊆cS c7 cf \ b₁ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                  have hsd:=card_sdiff_add_card_inter (cS c7 cf) b₁
                  rw [inter_eq_right.mpr hb1_sub,hwc7 cf,hb₁4] at hsd
                  change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                        ((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (ws7f cb1 : ℤ) - ((4 : ℕ) : ℤ)
                  rw [h1,← hc1e];omega
                · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                  have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                        ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                      ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₂).card : ℤ):=by
                    rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                    have b1:=hin7_dec v hv cf;have h4:=hb2_dec v hv
                    by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                  obtain ⟨hb1,hc1⟩:=hb₁c
                  have hsh_sub : b₁∩b₂⊆b₂∩cS c7 cf:=fun v hv =>
                    mem_inter.mpr ⟨(mem_inter.mp hv).2,mcS.mpr ⟨⟨b₁,hb1⟩,hc1.trans (Fin.ext hc1e.symm),(mem_inter.mp hv).1⟩⟩
                  have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈cS c7 cf∧v∈b₂) Vact) hVact_disj
                  have hc : ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₂)∪(b₁∩b₂)).card≤ szs7f cf.1 :=
                    (card_le_card (union_subset (fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩) hsh_sub)).trans
                    (hb₂_inter_le (hc1e.symm ▸ hcb1_ne_cb2))
                  rw [card_union_of_disjoint hdis,hI] at hc
                  change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                        ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs7f cb1 : ℤ) - (I : ℤ)
                  rw [h1,← hc1e];omega
              · have hc1' : (r - 69) / 2≠cb1:=hc1e
                have hbc1 : ¬ (Nat.beq ((r - 69) / 2) cb1=true):=fun h=>hc1e (Nat.beq_eq.mp h)
                simp only [if_neg hc1',if_neg hbc1]
                by_cases hc2e : cf.1=cb2
                · have hc2' : (r - 69) / 2=cb2:=hc2e
                  have hbc2 : Nat.beq ((r - 69) / 2) cb2=true:=Nat.beq_eq.mpr hc2e
                  simp only [if_pos hc2',if_pos hbc2]
                  by_cases hsub0 : (r - 69) % 2=0
                  · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                    have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                        ((Vact.filter fun v=>v∈cS c7 cf∧v∉b₂).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have b1:=hin7_dec v hv cf;have h4:=hb2_dec v hv
                      by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                    obtain ⟨hb2,hc2⟩:=hb₂c
                    have hb2_sub : b₂⊆cS c7 cf:=fun v hv=>mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (Fin.ext hc2e.symm),hv⟩
                    have hc:=card_le_card (show Vact.filter (fun v=>v∈cS c7 cf∧v∉b₂)⊆cS c7 cf \ b₂ from fun _ hv=>mem_sdiff.mpr (mem_filter.mp hv).2)
                    have hsd:=card_sdiff_add_card_inter (cS c7 cf) b₂
                    rw [inter_eq_right.mpr hb2_sub,hwc7 cf,hb₂4] at hsd
                    change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&!Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (ws7f cb2 : ℤ) - ((4 : ℕ) : ℤ)
                    rw [h1,← hc2e];omega
                  · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                    have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                        ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₁).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have b1:=hin7_dec v hv cf;have h4:=hb1_dec v hv
                      by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                    obtain ⟨hb2,hc2⟩:=hb₂c
                    have hsh_sub : b₁∩b₂⊆b₁∩cS c7 cf:=fun v hv =>
                      mem_inter.mpr ⟨(mem_inter.mp hv).1,mcS.mpr ⟨⟨b₂,hb2⟩,hc2.trans (Fin.ext hc2e.symm),(mem_inter.mp hv).2⟩⟩
                    have hdis:=disjoint_of_subset_left (filter_subset (fun v=>v∈cS c7 cf∧v∈b₁) Vact) hVact_disj
                    have hc : ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₁)∪(b₁∩b₂)).card≤ szs7f cf.1 :=
                      (card_le_card (union_subset (fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩) hsh_sub)).trans
                      (hb₁_inter_le hc1e)
                    rw [card_union_of_disjoint hdis,hI] at hc
                    change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs7f cb2 : ℤ) - (I : ℤ)
                    rw [h1,← hc2e];omega
                · have hc2' : (r - 69) / 2≠cb2:=hc2e
                  have hbc2 : ¬ (Nat.beq ((r - 69) / 2) cb2=true):=fun h=>hc2e (Nat.beq_eq.mp h)
                  simp only [if_neg hc2',if_neg hbc2]
                  by_cases hsub0 : (r - 69) % 2=0
                  · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                    have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                        ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₁).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have b1:=hin7_dec v hv cf;have h4:=hb1_dec v hv
                      by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₁ <;> simp [b1,h4,hvc,hvb]
                    have hc:=(card_le_card (show Vact.filter (fun v=>v∈cS c7 cf∧v∈b₁)⊆b₁∩cS c7 cf from
                      fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩)).trans (hb₁_inter_le hc1e)
                    change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs7f cf.1 : ℤ) - ((0 : ℕ) : ℤ)
                    rw [h1];omega
                  · simp only [Nat.beq_eq,hsub0,↓reduceIte]
                    have h1 : ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                        ((Vact.filter fun v=>v∈cS c7 cf∧v∈b₂).card : ℤ):=by
                      rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
                      have b1:=hin7_dec v hv cf;have h4:=hb2_dec v hv
                      by_cases hvc : v∈cS c7 cf <;> by_cases hvb : v∈b₂ <;> simp [b1,h4,hvc,hvb]
                    have hc:=(card_le_card (show Vact.filter (fun v=>v∈cS c7 cf∧v∈b₂)⊆b₂∩cS c7 cf from
                      fun _ hv=>mem_inter.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩)).trans (hb₂_inter_le hc2e)
                    change ∑ v∈Vact,(((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                          ((if s7I7 (rowD (ty v)) cf.1&&Nat.beq (rowD (ty v)).b4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ))≤ (szs7f cf.1 : ℤ) - ((0 : ℕ) : ℤ)
                    rw [h1];omega
          · have hnf : (!Nat.beq cb1 cb2)=false:=by cases h : !Nat.beq cb1 cb2;rfl;exact absurd h hsp
            simp [hnf]
        · simp only [Nat.blt_eq,hr83,↓reduceIte]
          by_cases hr83e : r=83
          · subst hr83e;simp only [Nat.beq_refl,↓reduceIte]
            cases hs : hasStar
            · simp
            · have h1 : ∑ v∈Vact,(((if true&&(rowD (ty v)).isS then (1,0) else (0,0) : ℕ × ℕ).1 : ℤ) -
                    ((if true&&(rowD (ty v)).isS then (1,0) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                  ((Vact.filter fun v=>(rowD (ty v)).isS=true).card : ℤ):=by
                rw [card_filter,Nat.cast_sum];refine sum_congr rfl fun v _=>?_;cases (rowD (ty v)).isS <;> simp
              rw [h1,hstar_card hs];simp
          · simp only [Nat.beq_eq,hr83e,↓reduceIte]
            by_cases hr84e : r=84
            · subst hr84e;simp only [Nat.beq_refl,↓reduceIte]
              cases hs : hasStar
              · simp
              · have h1 : ∑ v∈Vact,(((if true&&(rowD (ty v)).isS then (0,1) else (0,0) : ℕ × ℕ).1 : ℤ) -
                      ((if true&&(rowD (ty v)).isS then (0,1) else (0,0) : ℕ × ℕ).2 : ℤ)) =
                    -((Vact.filter fun v=>(rowD (ty v)).isS=true).card : ℤ):=by
                  rw [card_filter,Nat.cast_sum,← sum_neg_distrib];refine sum_congr rfl fun v _=>?_
                  cases (rowD (ty v)).isS <;> simp
                rw [h1,hstar_card hs];simp
            · simp [Nat.beq_eq,hr84e]
private lemma wsq_avail_sp7 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c7 : ↑L3→ Fin 7) (ws : ℕ→ ℕ)
    (hws7 : ∀ c : Fin 6,(cS c7 ⟨c.1,by omega⟩).card=ws c.1)
    (v : Fin 13) (c : Fin 6) (hv_nc : v∉cS c7 ⟨c.1,by omega⟩)
    (Fcols : Finset (Fin 7))
    (hFcols_hit : ∀ f∈Fcols,∃ A : ↑L3,c7 A=f∧v∈A.1∧(A.1∩cS c7 ⟨c.1,by omega⟩).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fcols.card ≤
      ws c.1+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 ⟨c.1,by omega⟩)).card:=by
  let Sc:=cS c7 ⟨c.1,by omega⟩
  let E2:=L.filter fun e=>e.card=2∧v∈e
  let Edisj:=L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc
  let Ehit:=E2.filter fun e=>(e∩Sc).Nonempty
  have hpart : E2.card=Edisj.card+Ehit.card:=by
    have hdisj : Disjoint Edisj Ehit:=disjoint_left.mpr fun e h1 h2 =>
      (mem_filter.mp h2).2.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2.2.2)
    have hun : Edisj∪Ehit=E2:=by
      ext e;simp only [Edisj,Ehit,E2,mem_union,mem_filter];constructor
      · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
      · rintro ⟨hL,h2,hv⟩;by_cases hd : Disjoint e Sc
        · left;exact ⟨hL,h2,hv,hd⟩
        · right;exact ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr fun he=>hd (Finset.disjoint_iff_inter_eq_empty.mpr he)⟩
    rw [← hun,card_union_of_disjoint hdisj]
  let uE (e : B13) (he : e∈Ehit) : Fin 13:=((mem_filter.mp he).2).choose
  let uF (f : Fin 7) (hf : f∈Fcols) : Fin 13:=((hFcols_hit f hf).choose_spec.2.2).choose
  let SE : Finset (Fin 13):=Ehit.attach.image fun e=>uE e.1 e.2
  let SF : Finset (Fin 13):=Fcols.attach.image fun f=>uF f.1 f.2
  have hSE_sub : SE⊆Sc:=fun u hu=>by
    obtain ⟨e,_,rfl⟩:=mem_image.mp hu;exact (mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).2
  have hSF_sub : SF⊆Sc:=fun u hu=>by
    obtain ⟨f,_,rfl⟩:=mem_image.mp hu;exact (mem_inter.mp ((hFcols_hit f.1 f.2).choose_spec.2.2).choose_spec).2
  have hSE_card : SE.card=Ehit.card:=by
    rw [show Ehit.card=Ehit.attach.card from card_attach.symm]
    refine card_image_of_injective _ fun e1 e2 heq=>Subtype.ext ?_
    have hu1:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).1
    have hu1S:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).2
    have hu2' : uE e2.1 e2.2∈e2.1:=(mem_inter.mp ((mem_filter.mp e2.2).2).choose_spec).1
    have hu2 : uE e1.1 e1.2∈e2.1:=heq.symm ▸ hu2'
    have hne_vu : v≠uE e1.1 e1.2:=fun h=>hv_nc (h ▸ hu1S)
    by_contra hne
    have h2 : ({v,uE e1.1 e1.2} : Finset (Fin 13))⊆e1.1∩e2.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e1.2).1).2.2,(mem_filter.mp (mem_filter.mp e2.2).1).2.2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
    have hc:=(card_le_card h2).trans (hlin e1.1 (mem_filter.mp (mem_filter.mp e1.2).1).1 e2.1 (mem_filter.mp (mem_filter.mp e2.2).1).1 hne)
    rw [card_pair hne_vu] at hc;omega
  have hSF_card : SF.card=Fcols.card:=by
    rw [show Fcols.card=Fcols.attach.card from card_attach.symm]
    refine card_image_of_injective _ fun f1 f2 heq=>Subtype.ext ?_
    let A1:=(hFcols_hit f1.1 f1.2).choose;let A2:=(hFcols_hit f2.1 f2.2).choose
    have hA1:=(hFcols_hit f1.1 f1.2).choose_spec;have hA2:=(hFcols_hit f2.1 f2.2).choose_spec
    have hu1:=(mem_inter.mp hA1.2.2.choose_spec).1;have hu1S:=(mem_inter.mp hA1.2.2.choose_spec).2
    have hu2' : uF f2.1 f2.2∈A2.1:=(mem_inter.mp hA2.2.2.choose_spec).1
    have hu2 : uF f1.1 f1.2∈A2.1:=heq.symm ▸ hu2'
    have hne_vu : v≠uF f1.1 f1.2:=fun h=>hv_nc (h ▸ hu1S)
    have hAeq : A1.1=A2.1:=by
      by_contra hne
      have h2 : ({v,uF f1.1 f1.2} : Finset (Fin 13))⊆A1.1∩A2.1:=fun x hx=>by
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hA1.2.1,hA2.2.1⟩
        · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
      have hc:=(card_le_card h2).trans (hlin A1.1 ((mem_L3_iff__d2 hL3_def).mp A1.2).1 A2.1 ((mem_L3_iff__d2 hL3_def).mp A2.2).1 hne)
      rw [card_pair hne_vu] at hc;omega
    exact hA1.1.symm.trans ((congrArg c7 (Subtype.ext hAeq)).trans hA2.1)
  have hdisj_SF : Disjoint SE SF:=disjoint_left.mpr fun u huE huF=>by
    obtain ⟨e,_,rfl⟩:=mem_image.mp huE;obtain ⟨f,_,heq⟩:=mem_image.mp huF
    let A:=(hFcols_hit f.1 f.2).choose;have hA:=(hFcols_hit f.1 f.2).choose_spec
    have hAL:=((mem_L3_iff__d2 hL3_def).mp A.2).1;have hA3:=((mem_L3_iff__d2 hL3_def).mp A.2).2
    have hEL:=(mem_filter.mp (mem_filter.mp e.2).1).1;have hE2:=(mem_filter.mp (mem_filter.mp e.2).1).2.1
    have hEv:=(mem_filter.mp (mem_filter.mp e.2).1).2.2
    have hu1:=(mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).1
    have hu1S:=(mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).2
    have hu2' : uF f.1 f.2∈A.1:=(mem_inter.mp hA.2.2.choose_spec).1
    have hu2 : uE e.1 e.2∈A.1:=heq ▸ hu2'
    have hne_vu : v≠uE e.1 e.2:=fun h=>hv_nc (h ▸ hu1S)
    have hne_eA : e.1≠A.1:=fun h=>by rw [h] at hE2;omega
    have h2 : ({v,uE e.1 e.2} : Finset (Fin 13))⊆e.1∩A.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hEv,hA.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
    have hc:=(card_le_card h2).trans (hlin e.1 hEL A.1 hAL hne_eA)
    rw [card_pair hne_vu] at hc;omega
  have hcard_le : Ehit.card+Fcols.card≤ ws c.1:=by
    rw [← hSE_card,← hSF_card,← card_union_of_disjoint hdisj_SF,← hws7 c]
    exact card_le_card (union_subset hSE_sub hSF_sub)
  change E2.card+Fcols.card≤ ws c.1+Edisj.card;omega
private lemma avf_ge_one_sp7 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (S : B13) (v w : Fin 13) (hvw : v≠w) (hvS : v∉S) (hwS : w∉S)
    (hno3 : ∀ b∈L3,v∈b→ w∉b) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e S).card:=by
  obtain ⟨e,heL,hve,hwe⟩:=hcov v w hvw
  have he2 : e.card=2:=by
    have hge2:=hsize e heL;by_contra hne
    exact hno3 e ((mem_L3_iff__d2 hL3_def).mpr ⟨heL,by omega⟩) hve hwe
  have he_eq : e={v,w}:=by
    refine (eq_of_subset_of_card_le (fun x hx=>?_) (by rw [card_pair hvw,he2])).symm
    rcases mem_insert.mp hx with rfl | hx';exact hve;rw [mem_singleton.mp hx'];exact hwe
  have hdisj : Disjoint e S:=Finset.disjoint_left.mpr fun x hxe hxS=>by
    rw [he_eq] at hxe;rcases mem_insert.mp hxe with rfl | hx'
    · exact hvS hxS
    · rw [mem_singleton.mp hx'] at hxS;exact hwS hxS
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨heL,he2,hve,hdisj⟩⟩
private lemma d3_eq_color_count_sp7 {L3 : Finset B13}
    (c7 : ↑L3→ Fin 7) (hc7 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B) (v : Fin 13) :
    (L3.filter fun b=>v∈b).card =
      (Finset.univ.filter fun c : Fin 6=>v∈cS c7 ⟨c.1,by omega⟩).card +
      (if v∈cS c7 6 then 1 else 0):=by
  have hcard7 : (L3.filter fun b=>v∈b).card=(Finset.univ.filter fun c : Fin 7=>v∈cS c7 c).card:=by
    refine card_bij (fun b hb=>c7 ⟨b,(mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb;exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,rfl,(mem_filter.mp hb).2⟩⟩
    · intro b1 hb1 b2 hb2 heq;by_contra hne
      exact hc7 ⟨b1,(mem_filter.mp hb1).1⟩ ⟨b2,(mem_filter.mp hb2).1⟩
        (fun h=>hne (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨(mem_filter.mp hb1).2,(mem_filter.mp hb2).2⟩⟩ heq
    · intro c hc;obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
      exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hBc⟩
  rw [hcard7,card_filter,Fin.sum_univ_castSucc,card_filter];rfl
set_option maxHeartbeats 1200000 in
private theorem close_k6_sp7_mode (L : Finset B13) {L3 : Finset B13}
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
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (szs6 ws6 n4s6 : ℕ→ ℕ)
    (hsz6 : ∀ i : Fin 6,cSz6 c3 (c6 i)=szs6 i.1)
    (hws6 : ∀ i : Fin 6,cWt6 c3 (c6 i)=ws6 i.1)
    (hn46 : ∀ i : Fin 6,(Finset.univ.filter fun B : ↑L3=>c3 B=c6 i∧B.1.card=4).card=n4s6 i.1)
    (hhit1 : ∀ (a b : Fin 6),a≠b→ 2≤ cSz6 c3 a→ ∀ A : ↑L3,c3 A=a →
      cWt6 c3 a < cWt6 c3 b+A.1.card→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit2 : ∀ (a b d : Fin 6),a≠b→ d≠a→ d≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 d →
      ∀ A : ↑L3,c3 A=a→ ∀ C : ↑L3,c3 C=d →
      C.1.card*(cWt6 c3 d - C.1.card) < A.1.card*cWt6 c3 b →
      ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (hhit3 : ∀ (a b : Fin 6),a≠b→ cSz6 c3 a=1→ 2≤ cSz6 c3 b →
      ∀ A : ↑L3,c3 A=a→ A.1.card=4→ ∀ C : ↑L3,c3 C=b→ C.1.card=3 →
      3 < cWt6 c3 b→ ∃ B : ↑L3,c3 B=b∧(A.1∩B.1).Nonempty)
    (ordF : Fin 6→ Fin 6) (hord_inj : Function.Injective ordF) (order : ℕ→ ℕ)
    (hord_eq : ∀ c : Fin 6,order c.1=(ordF c).1)
    (c7 : ↑L3→ Fin 7) (Bsp : ↑L3)
    (hc7 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B)
    (L3c splitNew cb1 cb2 I : ℕ) (szs ws : ℕ→ ℕ)
    (hL3c : L3.card=L3c) (hsp_lt : splitNew < 6) (hcb1_lt : cb1 < 6) (hcb2_lt : cb2 < 6)
    (hBsp_c : c3 Bsp=c6 (ordF ⟨splitNew,hsp_lt⟩)) (hBsp_3 : Bsp.1.card=3) (hBsp_7 : c7 Bsp=6)
    (hc7_ne_Bsp : ∀ A : ↑L3,A≠Bsp→ ∀ c : Fin 6,c7 A=⟨c.1,by omega⟩↔ c3 A=c6 (ordF c))
    (hS6_eq : cS c7 6=Bsp.1)
    (hdisj_sp : Disjoint (cS c7 ⟨splitNew,by omega⟩) (cS c7 6))
    (hSne_eq : ∀ c : Fin 6,c.1≠splitNew→ cS c7 ⟨c.1,by omega⟩=cS c3 (c6 (ordF c)))
    (hb₁c : ∃ h1 : b₁∈L3,c7 ⟨b₁,h1⟩=⟨cb1,by omega⟩)
    (hb₂c : ∃ h2 : b₂∈L3,c7 ⟨b₂,h2⟩=⟨cb2,by omega⟩)
    (hI : (b₁∩b₂).card=I)
    (hsz7 : ∀ c : Fin 6,(Finset.univ.filter fun B : ↑L3=>c7 B=⟨c.1,by omega⟩).card=szs c.1)
    (hws7 : ∀ c : Fin 6,(cS c7 ⟨c.1,by omega⟩).card=ws c.1)
    (hsz_last : (Finset.univ.filter fun B : ↑L3=>c7 B=6).card=1)
    (hw_last : (cS c7 6).card=3)
    (vstar : Option (Fin 13)) (Vact : B13) (hVact_disj : Disjoint Vact (b₁∩b₂))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c7 6 then 5 else 6)
    (hasStar : Bool) (avfMode c5New : ℕ)
    (hAvf1 : avfMode=1→ ∃ w : Fin 13,(L3.filter fun b=>w∈b).card=0∧vstar=some w)
    (hAvf2 : avfMode=2→ ∃ (hc5 : c5New < 6) (w : Fin 13),
      (L3.filter fun b=>w∈b).card=1∧w∈cS c7 ⟨c5New,by omega⟩)
    (rows : List K7TRow) (D : ℕ)
    (validSig : ℕ→ ℕ→ ℕ→ Bool→ Bool) (tyOf : ℕ→ ℕ→ ℕ→ Bool→ ℕ)
    (hInfeas : ℕ→ List (ℕ × ℕ)) (cHucInfeas : ℕ→ ℕ→ ℕ→ List (ℕ × ℕ)) (capOf : ℕ→ ℕ→ FastCap)
    (hvalid : ∀ v∈Vact,
      validSig (mask6Of fun c : Fin 6=>v∈cS c7 ⟨c.1,by omega⟩)
        (if v∈cS c7 6 then 1 else 0)
        (if v∈b₁ then 1 else if v∈b₂ then 2 else 0)
        (decide (vstar=some v))=true)
    (hstar_card : hasStar=true→ (Vact.filter fun v=>decide (vstar=some v)=true).card=1)
    (hsig : checkSP7SigTableFast rows szs6 ws6 n4s6 order ws splitNew cb1 cb2 avfMode c5New validSig tyOf=true)
    (hflow : checkFlowTable 6 rows.length D
      (fun i=>(rows.getD i sp7DfltRow).nd)
      (fun i c=>(rows.getD i sp7DfltRow).cAllow c)
      (fun i c=>(rows.getD i sp7DfltRow).cPairG c)
      (fun i c=>(rows.getD i sp7DfltRow).cAvf c)
      (fun i c=>(rows.getD i sp7DfltRow).cPrev c)
      (fun i c=>(rows.getD i sp7DfltRow).cSc c)
      (fun i c=>(rows.getD i sp7DfltRow).cX c)=true)
    (hcap_chk : checkAllCapFast rows 85 L3c 2 D ws
      (s7AN splitNew cb1 cb2 hasStar)
      (s7BN L3c splitNew cb1 cb2 I szs ws hasStar)
      hInfeas cHucInfeas capOf=true) :
    False:=by
  let dflt : K7TRow:=sp7DfltRow
  let rowD (i : ℕ) : K7TRow:=rows.getD i dflt
  have hrowD_eq : ∀ i (hi : i < rows.length),rowD i=rows.get ⟨i,hi⟩:=fun i hi=>by
    dsimp only [rowD];simp [List.getD_eq_getElem?_getD,hi]
  have hb4 : ∀ b∈L,b.card≤ 4:=fun b hb=>by
    by_cases h1 : b=b₁;exact h1 ▸ le_of_eq hb₁4
    by_cases h2 : b=b₂;exact h2 ▸ le_of_eq hb₂4
    exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b=>b.card=4)={b₁,b₂}:=by
    ext b;simp only [mem_filter,mem_insert,mem_singleton];constructor
    · rintro ⟨hbL,h4⟩;by_contra h;push Not at h;have:=hrest3 b hbL h.1 h.2;omega
    · rintro (rfl | rfl);exact ⟨hb₁L,hb₁4⟩;exact ⟨hb₂L,hb₂4⟩
  have hn4 : (L.filter fun b=>b.card=4).card=2:=by rw [hL4_eq,card_pair hne12]
  let m6 (v : Fin 13) : ℕ:=mask6Of fun c : Fin 6=>v∈cS c7 ⟨c.1,by omega⟩
  let sl (v : Fin 13) : ℕ:=if v∈cS c7 6 then 1 else 0
  let b4id (v : Fin 13) : ℕ:=if v∈b₁ then 1 else if v∈b₂ then 2 else 0
  let isS (v : Fin 13) : Bool:=decide (vstar=some v)
  let ty (v : Fin 13) : ℕ:=tyOf (m6 v) (sl v) (b4id v) (isS v)
  have hsig_v : ∀ v∈Vact,
      let i:=ty v;let t:=rowD i
      let d3:=pop6 (m6 v)+sl v;let d4:=if b4id v=0 then 0 else 1;let d2:=12 - 2*d3 - d4
      let rem:=if isS v then (if sl v=1 then 6 else 7) else (if sl v=1 then 5 else 6)
      i < rows.length∧t.d3=d3∧t.d4=d4∧t.sl=sl v∧t.isS=isS v∧
      ((!Nat.beq cb1 cb2)=true→ t.b4=b4id v)∧
      d2 - t.nd≤ rem∧
      ∀ c : Fin 6,t.inC c.1=Nat.testBit (m6 v) c.1∧
        (t.cAllow c.1=true→ Nat.testBit (m6 v) c.1=false∧
          t.cAvf c.1≤ s7AB szs6 ws6 n4s6 order ws splitNew cb1 cb2 avfMode c5New (m6 v) (sl v) (b4id v) (isS v) c.1):=by
    intro v hv
    unfold checkSP7SigTableFast at hsig
    simp only [List.all_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hsig
    have h1:=hsig (m6 v) (mask6Of_lt _) (sl v) (by dsimp [sl];split_ifs <;> omega)
      (b4id v) (by dsimp [b4id];split_ifs <;> omega) (isS v) (by cases isS v <;> simp)
    rw [if_pos (hvalid v hv)] at h1
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at h1
    refine ⟨h1.1.1.1.1.1.1.1,h1.1.1.1.1.1.1.2,h1.1.1.1.1.1.2,h1.1.1.1.1.2,h1.1.1.1.2,?_,h1.1.2,?_⟩
    · intro hsp;have:=h1.1.1.2;rw [if_pos hsp] at this;exact Nat.beq_eq.mp this
    · intro c;have hc:=h1.2 c.1 c.2
      refine ⟨hc.1,fun hal=>?_⟩
      have hc2:=hc.2;rw [if_pos hal] at hc2
      simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq] at hc2
      exact hc2
  have hd3_v : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=pop6 (m6 v)+sl v:=fun v _=>by
    rw [d3_eq_color_count_sp7 c7 hc7 v,pop6_mask6Of];simp [sl];congr 1;ext c;simp
  have hd4_v : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=if b4id v=0 then 0 else 1:=fun v hv=>by
    have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
    rw [hL4_eq];dsimp only [b4id]
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · exact absurd ⟨h1,h2⟩ hnot12
    · simp [filter_insert,filter_singleton,h1,h2,hne12]
    · simp [filter_insert,filter_singleton,h1,h2,hne12]
    · simp [filter_insert,filter_singleton,h1,h2,hne12]
  have hd3_eq : ∀ v∈Vact,(L3.filter fun b=>v∈b).card=(rowD (ty v)).d3:=fun v hv =>
    (hd3_v v hv).trans (hsig_v v hv).2.1.symm
  have hd4_eq : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowD (ty v)).d4:=fun v hv =>
    (hd4_v v hv).trans (hsig_v v hv).2.2.1.symm
  have hsl_eq : ∀ v∈Vact,(rowD (ty v)).sl=if v∈cS c7 6 then 1 else 0:=fun v hv =>
    (hsig_v v hv).2.2.2.1
  have hinCB : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).inC c.1=true↔ v∈cS c7 ⟨c.1,by omega⟩:=fun v hv c=>by
    rw [((hsig_v v hv).2.2.2.2.2.2.2 c).1,testBit_mask6Of]
  have hallow_disj : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true→ v∉cS c7 ⟨c.1,by omega⟩:=fun v hv c hal=>by
    have hf:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).1
    intro hm;rw [(testBit_mask6Of (fun c' : Fin 6=>v∈cS c7 ⟨c'.1,by omega⟩) c).mpr hm] at hf;exact absurd hf (by decide)
  have hb4id_eq : (!Nat.beq cb1 cb2)=true→ ∀ v∈Vact,((rowD (ty v)).b4=1↔ v∈b₁)∧((rowD (ty v)).b4=2↔ v∈b₂):=fun hsp v hv=>by
    have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
    have hbe:=(hsig_v v hv).2.2.2.2.2.1 hsp;dsimp only [b4id] at hbe
    by_cases h1 : v∈b₁ <;> by_cases h2 : v∈b₂
    · exact absurd ⟨h1,h2⟩ hnot12
    · simp [h1,h2] at hbe ⊢;omega
    · simp [h1,h2] at hbe ⊢;omega
    · simp [h1,h2] at hbe ⊢;omega
  have hstar_card' : hasStar=true→ (Vact.filter fun v=>(rowD (ty v)).isS=true).card=1:=fun hs=>by
    have heq : Vact.filter (fun v=>(rowD (ty v)).isS=true)=Vact.filter (fun v=>decide (vstar=some v)=true):=by
      ext v;simp only [mem_filter];exact ⟨fun ⟨hv,h⟩=>⟨hv,(hsig_v v hv).2.2.2.2.1.symm.trans h⟩,
        fun ⟨hv,h⟩=>⟨hv,(hsig_v v hv).2.2.2.2.1.trans h⟩⟩
    rw [heq];exact hstar_card hs
  have hcan_hit:=sp7CanHit_sound hL3_def b₁ b₂ hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj szs6 ws6 n4s6 hsz6 hws6 hn46 hhit1 hhit2 hhit3
  have havf : ∀ v∈Vact,∀ c : Fin 6,(rowD (ty v)).cAllow c.1=true →
      (rowD (ty v)).cAvf c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 ⟨c.1,by omega⟩)).card:=by
    intro v hv c hal
    have hv_nc:=hallow_disj v hv c hal
    have hdeg:=degI12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hav_le:=(((hsig_v v hv).2.2.2.2.2.2.2 c).2 hal).2
    have hraw_wsq : (L.filter fun e=>e.card=2∧v∈e).card +
        s7Bn szs6 ws6 n4s6 order splitNew cb1 cb2 (m6 v) (sl v) (b4id v) c.1 ≤
        ws c.1+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 ⟨c.1,by omega⟩)).card:=by
      by_cases hcs : c.1=splitNew
      · unfold s7Bn;rw [if_pos (Nat.beq_eq.mpr hcs)]
        have:=wsq_avail_sp7 L hL3_def hlin c7 ws hws7 v c hv_nc ∅ (fun _ h=>by simp at h)
        simp only [card_empty,add_zero] at this;exact this
      · unfold s7Bn;rw [if_neg (fun h=>hcs (Nat.beq_eq.mp h))];dsimp only
        let splitB4:=!(Nat.beq cb1 cb2)
        let cbMe:=if Nat.beq (b4id v) 0 then 99 else if splitB4 then (if Nat.beq (b4id v) 1 then cb1 else cb2) else cb1
        let predF (f : ℕ) : Bool :=
          Nat.testBit (m6 v) f &&
          s7CH szs6 ws6 n4s6 (order f) (order c.1) (if Nat.beq f cbMe then 4 else 3)
        let predSl : Bool:=Nat.beq (sl v) 1&&s7CH szs6 ws6 n4s6 (order splitNew) (order c.1) 3
        let Fcols : Finset (Fin 7):=Finset.univ.filter fun f : Fin 7 =>
          if h6 : f.1 < 6 then predF f.1=true else predSl=true
        have hFcols_card : Fcols.card=(if predSl=true then 1 else 0)+(List.range 6).countP predF:=by
          have hsub : Fcols.card=(Finset.univ.filter fun f : Fin 6=>predF f.1=true).card+(if predSl=true then 1 else 0):=by
            rw [card_filter,Fin.sum_univ_castSucc,card_filter]
            refine congrArg₂ (·+·) (sum_congr rfl fun f _=>by simp [f.2]) (by simp)
          rw [hsub,add_comm];congr 1
          have hcp : (List.range 6).countP predF=∑ i : Fin 6,if predF i.1=true then 1 else 0:=by
            rw [Fin.sum_univ_six];simp [List.range_succ,List.countP_cons];omega
          rw [card_filter,hcp]
        have hFcols_hit : ∀ f∈Fcols,∃ A : ↑L3,c7 A=f∧v∈A.1∧(A.1∩cS c7 ⟨c.1,by omega⟩).Nonempty:=by
          intro f hf;have hp:=(mem_filter.mp hf).2
          have hSc_eq : cS c7 ⟨c.1,by omega⟩=cS c3 (c6 (ordF c)):=hSne_eq c hcs
          by_cases h6 : f.1 < 6
          · rw [dif_pos h6] at hp;simp only [predF,Bool.and_eq_true] at hp
            have hvf : v∈cS c7 f:=(testBit_mask6Of (fun c' : Fin 6=>v∈cS c7 ⟨c'.1,by omega⟩) ⟨f.1,h6⟩).mp hp.1
            obtain ⟨A,hAf,hvA⟩:=mcS.mp hvf
            have hAne : A≠Bsp:=fun h=>by rw [h,hBsp_7] at hAf;have:=congrArg Fin.val hAf;dsimp at this;omega
            have hAc3 : c3 A=c6 (ordF ⟨f.1,h6⟩):=(hc7_ne_Bsp A hAne ⟨f.1,h6⟩).mp hAf
            have hnot12 : ¬ (v∈b₁∧v∈b₂):=fun h=>disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
            have hAL:=((mem_L3_iff__d2 hL3_def).mp A.2).1
            have hAcard : A.1.card=if Nat.beq f.1 cbMe then 4 else 3:=by
              obtain ⟨h1,hc1⟩:=hb₁c;obtain ⟨h2,hc2⟩:=hb₂c
              by_cases hA1 : A.1=b₁
              · have hvb1 : v∈b₁:=hA1 ▸ hvA
                have hb41 : b4id v=1:=by dsimp only [b4id];rw [if_pos hvb1]
                have hf1 : f.1=cb1:=by have : f=⟨cb1,by omega⟩:=hAf.symm.trans ((congrArg c7 (Subtype.ext hA1)).trans hc1);exact congrArg Fin.val this
                have hcbm : cbMe=cb1:=by
                  dsimp only [cbMe,splitB4];rw [hb41]
                  by_cases h12 : cb1=cb2 <;> simp [Nat.beq_eq,h12]
                rw [hA1,hb₁4,hcbm,hf1];simp
              · by_cases hA2 : A.1=b₂
                · have hvb2 : v∈b₂:=hA2 ▸ hvA
                  have hvnb1 : v∉b₁:=fun h=>hnot12 ⟨h,hvb2⟩
                  have hb42 : b4id v=2:=by dsimp only [b4id];rw [if_neg hvnb1,if_pos hvb2]
                  have hf2 : f.1=cb2:=by have : f=⟨cb2,by omega⟩:=hAf.symm.trans ((congrArg c7 (Subtype.ext hA2)).trans hc2);exact congrArg Fin.val this
                  have hcbm : cbMe=cb2:=by
                    dsimp only [cbMe,splitB4];rw [hb42]
                    by_cases h12 : cb1=cb2 <;> simp [Nat.beq_eq,h12]
                  rw [hA2,hb₂4,hcbm,hf2];simp
                · have hA3 : A.1.card=3:=by
                    have:=hrest3 A.1 hAL hA1 hA2
                    have:=((mem_L3_iff__d2 hL3_def).mp A.2).2;omega
                  have hne_cm : f.1≠cbMe:=by
                    intro heq;dsimp only [cbMe,splitB4] at heq
                    by_cases hb0 : b4id v=0
                    · rw [if_pos (Nat.beq_eq.mpr hb0)] at heq;omega
                    · rw [if_neg (fun h=>hb0 (Nat.beq_eq.mp h))] at heq
                      have hvb12 : v∈b₁∨v∈b₂:=by
                        dsimp only [b4id] at hb0;by_cases h1' : v∈b₁;left;exact h1'
                        by_cases h2' : v∈b₂;right;exact h2';rw [if_neg h1',if_neg h2'] at hb0;exact absurd rfl hb0
                      rcases hvb12 with hvb1 | hvb2
                      · have hb41 : b4id v=1:=by dsimp only [b4id];rw [if_pos hvb1]
                        have hf1 : f.1=cb1:=by
                          rw [hb41] at heq;by_cases h12 : cb1=cb2 <;> simp [Nat.beq_eq,h12] at heq <;> omega
                        have hceq : c7 A=c7 ⟨b₁,h1⟩:=hAf.trans ((Fin.ext hf1).trans hc1.symm)
                        exact hc7 A ⟨b₁,h1⟩ (fun h=>hA1 (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨hvA,hvb1⟩⟩ hceq
                      · have hvnb1 : v∉b₁:=fun h=>hnot12 ⟨h,hvb2⟩
                        have hb42 : b4id v=2:=by dsimp only [b4id];rw [if_neg hvnb1,if_pos hvb2]
                        have hf2 : f.1=cb2:=by
                          rw [hb42] at heq
                          by_cases h12 : cb1=cb2
                          · rw [if_neg (by simp [Nat.beq_eq,h12])] at heq;omega
                          · have hbf : Nat.beq cb1 cb2=false:=by
                              cases h : Nat.beq cb1 cb2;rfl;exact absurd (Nat.beq_eq.mp h) h12
                            rw [if_pos (by simp [hbf]),if_neg (by simp [Nat.beq_eq])] at heq;exact heq
                        have hceq : c7 A=c7 ⟨b₂,h2⟩:=hAf.trans ((Fin.ext hf2).trans hc2.symm)
                        exact hc7 A ⟨b₂,h2⟩ (fun h=>hA2 (congrArg Subtype.val h)) ⟨v,mem_inter.mpr ⟨hvA,hvb2⟩⟩ hceq
                  rw [if_neg (fun h=>hne_cm (Nat.beq_eq.mp h))];exact hA3
            have hch' : s7CH szs6 ws6 n4s6 (ordF ⟨f.1,h6⟩).1 (ordF c).1 A.1.card=true:=by
              rw [← hord_eq ⟨f.1,h6⟩,← hord_eq c,hAcard];exact hp.2
            obtain ⟨B,hBc,x,hx⟩:=hcan_hit (ordF ⟨f.1,h6⟩) (ordF c) A.1.card A hAc3 rfl hch'
            exact ⟨A,hAf,hvA,x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hSc_eq ▸ mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩⟩⟩
          · rw [dif_neg h6] at hp;simp only [predSl,Bool.and_eq_true,Nat.beq_eq] at hp
            have hf6 : f=6:=Fin.ext (by omega)
            have hv6 : v∈cS c7 6:=by
              have h1:=hp.1;dsimp only [sl] at h1;by_contra h;rw [if_neg h] at h1;omega
            have hvBsp : v∈Bsp.1:=hS6_eq ▸ hv6
            have hch' : s7CH szs6 ws6 n4s6 (ordF ⟨splitNew,hsp_lt⟩).1 (ordF c).1 3=true:=by
              rw [← hord_eq ⟨splitNew,hsp_lt⟩,← hord_eq c];exact hp.2
            obtain ⟨B,hBc,x,hx⟩:=hcan_hit (ordF ⟨splitNew,hsp_lt⟩) (ordF c) 3 Bsp hBsp_c hBsp_3 hch'
            exact ⟨Bsp,hf6 ▸ hBsp_7,hvBsp,x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hSc_eq ▸ mcS.mpr ⟨B,hBc,(mem_inter.mp hx).2⟩⟩⟩
        have hraw:=wsq_avail_sp7 L hL3_def hlin c7 ws hws7 v c hv_nc Fcols hFcols_hit
        rw [hFcols_card] at hraw;exact hraw
    unfold s7AB at hav_le;dsimp only at hav_le
    by_cases hfl1 : ((Nat.beq avfMode 1&&!isS v)||(Nat.beq avfMode 2&&!Nat.testBit (m6 v) c5New&&c.1 != c5New))=true
    · rw [if_pos hfl1] at hav_le
      have hone : 1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 ⟨c.1,by omega⟩)).card:=by
        simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,bne_iff_ne] at hfl1
        rcases hfl1 with ⟨hm1,hns⟩ | ⟨⟨hm2,hnc5⟩,hcne⟩
        · obtain ⟨w,hw0,hwstar⟩:=hAvf1 hm1
          have hvw : v≠w:=fun h=>by
            subst h;dsimp only [isS] at hns;rw [decide_eq_true hwstar] at hns;exact absurd hns (by decide)
          have hw_nc : w∉cS c7 ⟨c.1,by omega⟩:=fun h=>by
            obtain ⟨B,_,hwB⟩:=mcS.mp h
            have : 0 < (L3.filter fun b=>w∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hwB⟩⟩
            omega
          exact avf_ge_one_sp7 L hL3_def hsize hcov _ v w hvw hv_nc hw_nc fun b hb _ hwb=>by
            have : 0 < (L3.filter fun b=>w∈b).card:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hwb⟩⟩;omega
        · obtain ⟨hc5,w,hw1,hwc5⟩:=hAvf2 hm2
          have hv_nc5 : v∉cS c7 ⟨c5New,by omega⟩:=fun h=>by
            have:=(testBit_mask6Of (fun c' : Fin 6=>v∈cS c7 ⟨c'.1,by omega⟩) ⟨c5New,hc5⟩).mpr h
            rw [this] at hnc5;exact absurd hnc5 (by decide)
          have hvw : v≠w:=fun h=>hv_nc5 (h ▸ hwc5)
          obtain ⟨Bw,hBwc,hwBw⟩:=mcS.mp hwc5
          have hw_nc : w∉cS c7 ⟨c.1,by omega⟩:=fun h=>by
            obtain ⟨B2,hB2c,hwB2⟩:=mcS.mp h
            have hneB : Bw.1≠B2.1:=fun heq=>by
              have : (⟨c5New,by omega⟩ : Fin 7)=⟨c.1,by omega⟩:=hBwc.symm.trans ((congrArg c7 (Subtype.ext heq)).trans hB2c)
              exact hcne (congrArg Fin.val this).symm
            have h2 : ({Bw.1,B2.1} : Finset B13)⊆L3.filter (fun b=>w∈b):=fun b hb=>by
              rcases mem_insert.mp hb with rfl | hb';exact mem_filter.mpr ⟨Bw.2,hwBw⟩;rw [mem_singleton.mp hb'];exact mem_filter.mpr ⟨B2.2,hwB2⟩
            have hc2:=card_le_card h2;rw [card_pair hneB] at hc2;omega
          exact avf_ge_one_sp7 L hL3_def hsize hcov _ v w hvw hv_nc hw_nc fun b hb hvb hwb=>by
            have hbeq : b=Bw.1:=by
              by_contra hne
              have h2 : ({b,Bw.1} : Finset B13)⊆L3.filter (fun x=>w∈x):=fun x hx=>by
                rcases mem_insert.mp hx with rfl | hx';exact mem_filter.mpr ⟨hb,hwb⟩;rw [mem_singleton.mp hx'];exact mem_filter.mpr ⟨Bw.2,hwBw⟩
              have hc2:=card_le_card h2;rw [card_pair hne] at hc2;omega
            exact hv_nc5 (mcS.mpr ⟨Bw,hBwc,hbeq ▸ hvb⟩)
      have hraw_le : (12 - 2*(pop6 (m6 v)+sl v) - (if Nat.beq (b4id v) 0 then 0 else 1)) +
          s7Bn szs6 ws6 n4s6 order splitNew cb1 cb2 (m6 v) (sl v) (b4id v) c.1 - ws c.1 ≤
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 ⟨c.1,by omega⟩)).card:=by
        by_cases hb0 : b4id v=0
        · rw [if_pos (Nat.beq_eq.mpr hb0)];rw [if_pos hb0] at hdeg;omega
        · rw [if_neg (fun h=>hb0 (Nat.beq_eq.mp h))];rw [if_neg hb0] at hdeg;omega
      omega
    · rw [if_neg hfl1] at hav_le
      by_cases hb0 : b4id v=0
      · rw [if_pos (Nat.beq_eq.mpr hb0)] at hav_le;rw [if_pos hb0] at hdeg;omega
      · rw [if_neg (fun h=>hb0 (Nat.beq_eq.mp h))] at hav_le;rw [if_neg hb0] at hdeg;omega
  have hnd_Vact : ∀ v∈Vact,(L.filter fun e=>e.card=2∧v∈e).card - (rowD (ty v)).nd ≤
      if vstar=some v then (if v∈cS c7 6 then 6 else 7)
      else (if v∈cS c7 6 then 5 else 6):=fun v hv=>by
    have hdeg:=degI12 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3_v v hv,hd4_v v hv] at hdeg
    have hrem:=(hsig_v v hv).2.2.2.2.2.2.1
    dsimp only [isS,sl] at hrem hdeg
    by_cases hvs : vstar=some v <;> by_cases hv6 : v∈cS c7 6
    · simp only [decide_eq_true hvs,if_pos hv6,if_pos hvs,↓reduceIte,one_ne_zero] at hrem hdeg ⊢;split_ifs at hrem hdeg <;> omega
    · simp only [decide_eq_true hvs,if_neg hv6,if_pos hvs,↓reduceIte,zero_ne_one] at hrem hdeg ⊢;split_ifs at hrem hdeg <;> omega
    · simp only [decide_eq_false hvs,if_pos hv6,if_neg hvs,↓reduceIte,Bool.false_eq_true,one_ne_zero] at hrem hdeg ⊢;split_ifs at hrem hdeg <;> omega
    · simp only [decide_eq_false hvs,if_neg hv6,if_neg hvs,↓reduceIte,Bool.false_eq_true,zero_ne_one] at hrem hdeg ⊢;split_ifs at hrem hdeg <;> omega
  have hFlow_unp:=hflow
  unfold checkFlowTable at hFlow_unp
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow_unp
  have hXT_le : ∀ i < rows.length,∀ c < 6,(rowD i).cX c≤ D:=fun i hi c hc=>((hFlow_unp.2 i hi).2 c hc).1
  have hsc_le_avf : ∀ i < rows.length,∀ c < 6,(rowD i).cAllow c=true →
      (rowD i).cSc c+(rowD i).cPrev c≤ (rowD i).cAvf c:=fun i hi c hc hal=>by
    have h1:=((hFlow_unp.2 i hi).2 c hc).2;rw [if_pos hal] at h1
    simp only [Bool.and_eq_true,Nat.ble_eq] at h1;exact h1.1.2
  have hbase:=hbase_k6_sp7 L hL3_def hsize hlin hcov hd3_le5 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3
    c7 hc7 L3c splitNew cb1 cb2 I szs ws hL3c hsp_lt hcb1_lt hcb2_lt hb₁c hb₂c hI hsz7 hws7 hsz_last hw_last hdisj_sp
    Vact hVact_disj hnd_out hasStar rowD ty hd3_eq hd4_eq hsl_eq hinCB hb4id_eq hstar_card'
  subst hL3_def
  have hcap:=hCap7 L hsize hlin hcov hb4 c7 (fun c : Fin 6=>⟨c.1,by omega⟩)
    (fun c : Fin 6=>ws c.1) ws (fun c=>hws7 c) (fun _=>rfl)
    L3c 2 hL3c hn4 Vact rows 85 D ty (fun v hv=>(hsig_v v hv).1)
    rowD hrowD_eq hd3_eq hd4_eq hinCB hallow_disj hXT_le hsc_le_avf havf
    (s7BA splitNew cb1 cb2 hasStar rowD) (s7BB L3c splitNew cb1 cb2 I szs ws hasStar) hbase
    (s7AN splitNew cb1 cb2 hasStar) (s7BN L3c splitNew cb1 cb2 I szs ws hasStar)
    (fun r _ i hi=>by unfold s7BA;rw [hrowD_eq i hi])
    (fun r _ i _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    hInfeas cHucInfeas capOf hcap_chk
  exact cDS L hMcore (m:=6) (by decide) c7 hc7 6 (fun c : Fin 6=>⟨c.1,by omega⟩)
    (fun a b h=>Fin.ext (Fin.mk.inj h))
    (fun c h=>by have:=congrArg Fin.val h;dsimp at this;omega)
    (fun c : Fin 6=>ws c.1) (fun c=>hws7 c)
    (by rw [hw_last];decide)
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


private def sp7Dflt : K7TRow := ⟨0,0,0,0,0,0,false,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

private def sp7ValidBase (splitNew cb1 cb2 : ℕ) (szs : ℕ → ℕ) (m6 sl b4 : ℕ) : Bool :=
  let d3 := pop6 m6 + sl
  let d4 := if Nat.beq b4 0 then 0 else 1
  let d2 := 12 - 2 * d3 - d4
  let splitB4 := !(Nat.beq cb1 cb2)
  let non4 (c : ℕ) : Bool := Nat.blt ((if Nat.beq c cb1 then 1 else 0) + (if Nat.beq c cb2 then 1 else 0)) (szs c)
  Nat.blt sl 2 && Nat.blt b4 3 && Nat.blt (if Nat.beq sl 1 then 5 else 6) d2 &&
  !(Nat.beq sl 1 && Nat.testBit m6 splitNew) &&
  if Nat.beq b4 0 then
    (List.range 6).all fun c => !Nat.testBit m6 c || non4 c
  else
    let cb := if splitB4 then (if Nat.beq b4 1 then cb1 else cb2) else cb1
    Nat.testBit m6 cb && (List.range 6).all fun c => Nat.beq c cb || !Nat.testBit m6 c || non4 c

private def sp7Rank (m6 sl b4 : ℕ) : ℕ :=
  let d3 := pop6 m6 + sl
  let d4 := if Nat.beq b4 0 then 0 else 1
  let d2 := 12 - 2 * d3 - d4
  let in0 := Nat.testBit m6 0
  if Nat.beq d2 12 then 0
  else if Nat.beq d2 10 && Nat.beq sl 1 then 1
  else if Nat.beq d2 10 && !in0 then 2
  else if Nat.beq d2 9 && !in0 then 3
  else if Nat.beq d2 8 && Nat.beq sl 1 && !in0 then 4
  else if Nat.beq d2 8 && Nat.beq sl 0 && !in0 then 5
  else if Nat.beq d2 10 then 6
  else if Nat.beq d2 9 then 7
  else if Nat.beq d2 8 && Nat.beq sl 1 then 8
  else if Nat.beq d2 8 && Nat.beq sl 0 then 9
  else 10

private def sp7ValidStd (splitNew cb1 cb2 m : ℕ) (szs : ℕ → ℕ) (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let rk := sp7Rank m6 sl b4
  sp7ValidBase splitNew cb1 cb2 szs m6 sl b4 &&
  if Nat.blt m 10 then
    if isS then Nat.beq rk m
    else if Nat.beq m 0 then Nat.blt 0 rk else Nat.ble m rk
  else
    !isS && Nat.beq rk 10

private def sp7ValidNo10 (splitNew cb1 cb2 c5New : ℕ) (szs : ℕ → ℕ) (m6 sl b4 : ℕ) (isS : Bool) : Bool :=
  let d3 := pop6 m6 + sl
  let d4 := if Nat.beq b4 0 then 0 else 1
  let d2 := 12 - 2 * d3 - d4
  sp7ValidBase splitNew cb1 cb2 szs m6 sl b4 &&
  if isS then Nat.beq b4 0 && Nat.beq sl 0 && Nat.beq m6 (2 ^ c5New)
  else Nat.blt d2 12 && !(Nat.beq d2 10 && (Nat.beq sl 1 || !Nat.beq m6 (2 ^ c5New)))

private lemma sp7_profile_setup {L L3 : Finset B13}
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
    (∀ i : Fin 6, (Finset.univ.filter fun B : ↑L3 => c3 B = c6 i ∧ B.1.card = 4).card = (if i = cb1F then 1 else 0) + (if i = cb2F then 1 else 0)) ∧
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
        rw [h1, hb₁4, if_pos hB1, if_neg hB2]
      · by_cases h2 : B.1 = b₂
        · have hB2 : B = ⟨b₂, hb₂L3⟩ := Subtype.ext h2
          have hB1 : B ≠ ⟨b₁, hb₁L3⟩ := fun h => h1 (congrArg Subtype.val h)
          rw [h2, hb₂4, if_neg hB1, if_pos hB2]
        · have hB1 : B ≠ ⟨b₁, hb₁L3⟩ := fun h => h1 (congrArg Subtype.val h)
          have hB2 : B ≠ ⟨b₂, hb₂L3⟩ := fun h => h2 (congrArg Subtype.val h)
          have h3 := ((mL3i hL3_def).mp B.2).2
          have hle := hrest3 B.1 ((mL3i hL3_def).mp B.2).1 h1 h2
          rw [if_neg hB1, if_neg hB2]; omega
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', sum_ite_eq']
    have m1 : (⟨b₁, hb₁L3⟩ : ↑L3) ∈ Finset.univ.filter (fun B : ↑L3 => c3 B = c6 i) ↔ i = cb1F := by
      simp only [mem_filter, mem_univ, true_and, hcb1c hb₁L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    have m2 : (⟨b₂, hb₂L3⟩ : ↑L3) ∈ Finset.univ.filter (fun B : ↑L3 => c3 B = c6 i) ↔ i = cb2F := by
      simp only [mem_filter, mem_univ, true_and, hcb2c hb₂L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    rw [if_congr m1 rfl rfl, if_congr m2 rfl rfl]
    by_cases e1 : i = cb1F <;> by_cases e2 : i = cb2F <;> simp only [e1, e2, ↓reduceIte] <;> ring
  have hn4 : ∀ i : Fin 6, (Finset.univ.filter fun B : ↑L3 => c3 B = c6 i ∧ B.1.card = 4).card = (if i = cb1F then 1 else 0) + (if i = cb2F then 1 else 0) := fun i => by
    have h4set : (Finset.univ.filter fun B : ↑L3 => c3 B = c6 i ∧ B.1.card = 4) =
        ({⟨b₁, hb₁L3⟩, ⟨b₂, hb₂L3⟩} : Finset (↑L3)).filter fun B => c3 B = c6 i := by
      ext B; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
      · rintro ⟨hBc, hB4⟩; refine ⟨?_, hBc⟩
        by_contra hnot; push Not at hnot
        have h1 : B.1 ≠ b₁ := fun h => hnot.1 (Subtype.ext h)
        have h2 : B.1 ≠ b₂ := fun h => hnot.2 (Subtype.ext h)
        have := hrest3 B.1 ((mL3i hL3_def).mp B.2).1 h1 h2; omega
      · rintro ⟨rfl | rfl, hBc⟩; exact ⟨hBc, hb₁4⟩; exact ⟨hBc, hb₂4⟩
    rw [h4set]
    have h12 : (⟨b₁, hb₁L3⟩ : ↑L3) ≠ ⟨b₂, hb₂L3⟩ := fun h => hne12 (congrArg Subtype.val h)
    have e1 : c3 ⟨b₁, hb₁L3⟩ = c6 i ↔ i = cb1F := by rw [hcb1c hb₁L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    have e2 : c3 ⟨b₂, hb₂L3⟩ = c6 i ↔ i = cb2F := by rw [hcb2c hb₂L3]; exact ⟨fun h => (hc6_inj h).symm, fun h => congrArg c6 h.symm⟩
    by_cases h1 : i = cb1F <;> by_cases h2 : i = cb2F
    · rw [if_pos h1, if_pos h2, filter_insert, if_pos (e1.mpr h1), filter_singleton, if_pos (e2.mpr h2), card_pair h12]
    · rw [if_pos h1, if_neg h2, filter_insert, if_pos (e1.mpr h1), filter_singleton, if_neg (fun h => h2 (e2.mp h)), insert_empty_eq, card_singleton]
    · rw [if_neg h1, if_pos h2, filter_insert, if_neg (fun h => h1 (e1.mp h)), filter_singleton, if_pos (e2.mpr h2), card_singleton]
    · rw [if_neg h1, if_neg h2, filter_insert, if_neg (fun h => h1 (e1.mp h)), filter_singleton, if_neg (fun h => h2 (e2.mp h)), card_empty]
  exact ⟨hsurj1, hL3sum, hwc, hn4, ⟨hb₁L3, hcb1c hb₁L3⟩, ⟨hb₂L3, hcb2c hb₂L3⟩⟩

private lemma sp7_d3_eq_color_count {L3 : Finset B13}
    (c7 : ↑L3 → Fin 7) (hc7 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) (v : Fin 13) :
    (L3.filter fun b => v ∈ b).card =
      (Finset.univ.filter fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩).card +
      (if v ∈ cS c7 6 then 1 else 0) := by
  have hcard7 : (L3.filter fun b => v ∈ b).card = (Finset.univ.filter fun c : Fin 7 => v ∈ cS c7 c).card := by
    refine card_bij (fun b hb => c7 ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb; exact mem_filter.mpr ⟨mem_univ _, mcS.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩
    · intro b1 hb1 b2 hb2 heq; by_contra hne
      exact hc7 ⟨b1, (mem_filter.mp hb1).1⟩ ⟨b2, (mem_filter.mp hb2).1⟩
        (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ heq
    · intro c hc; obtain ⟨B, hBc, hvB⟩ := mcS.mp (mem_filter.mp hc).2
      exact ⟨B.1, mem_filter.mpr ⟨B.2, hvB⟩, hBc⟩
  rw [hcard7, card_filter, Fin.sum_univ_castSucc, card_filter]; rfl

private lemma sp7_vact_base (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : B13) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hne12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4) (hrest3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c7 : ↑L3 → Fin 7) (hc7 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (splitNew cb1 cb2 : ℕ) (szs : ℕ → ℕ)
    (hsp_lt : splitNew < 6) (hcb1_lt : cb1 < 6) (hcb2_lt : cb2 < 6)
    (hdisj_sp : Disjoint (cS c7 ⟨splitNew, by omega⟩) (cS c7 6))
    (hb₁c : ∃ h1 : b₁ ∈ L3, c7 ⟨b₁, h1⟩ = ⟨cb1, by omega⟩)
    (hb₂c : ∃ h2 : b₂ ∈ L3, c7 ⟨b₂, h2⟩ = ⟨cb2, by omega⟩)
    (hsz7 : ∀ c : Fin 6, (Finset.univ.filter fun B : ↑L3 => c7 B = ⟨c.1, by omega⟩).card = szs c.1) :
    let Vact : B13 := Finset.univ.filter fun v : Fin 13 =>
      (if v ∈ cS c7 6 then 5 else 6) < (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    Disjoint Vact (b₁ ∩ b₂) ∧
    (∀ v : Fin 13, v ∉ Vact → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ if v ∈ cS c7 6 then 5 else 6) ∧
    (∀ v ∈ Vact,
      let m6 := mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩
      let sl := if v ∈ cS c7 6 then 1 else 0
      let b4 := if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0
      (L3.filter fun b => v ∈ b).card = pop6 m6 + sl ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = (if Nat.beq b4 0 then 0 else 1) ∧
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 - 2 * (pop6 m6 + sl) - (if Nat.beq b4 0 then 0 else 1) ∧
      sp7ValidBase splitNew cb1 cb2 szs m6 sl b4 = true) := by
  intro Vact
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb₁4.le; by_cases h2 : b = b₂; exact h2 ▸ hb₂4.le; exact (hrest3 b hb h1 h2).trans (by decide)
  have hL4_eq : L.filter (fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hbL, h4⟩; by_contra hn; push Not at hn; have := hrest3 b hbL hn.1 hn.2; omega
    · rintro (rfl | rfl); exact ⟨hb₁L, hb₁4⟩; exact ⟨hb₂L, hb₂4⟩
  have hVact_disj : Disjoint Vact (b₁ ∩ b₂) := disjoint_left.mpr fun v hvV hv12 => by
    have hvlt := (mem_filter.mp hvV).2
    have h1 := (mem_inter.mp hv12).1; have h2 := (mem_inter.mp hv12).2
    have hdeg := degI12 L hsize hlin hcov hb4 v
    have hd4_2 : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2 := by
      rw [hL4_eq, filter_insert, if_pos h1, filter_singleton, if_pos h2, card_pair hne12]
    have hd3_ge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
      have hsub : ({b₁, b₂} : Finset B13) ⊆ L3.filter fun b => v ∈ b := fun b hb => by
        rcases mem_insert.mp hb with rfl | hb'; exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₁L, by omega⟩, h1⟩
        rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₂L, by omega⟩, h2⟩
      calc 2 = ({b₁, b₂} : Finset B13).card := (card_pair hne12).symm
        _ ≤ _ := card_le_card hsub
    rw [← hL3_def, hd4_2] at hdeg
    by_cases hv6 : v ∈ cS c7 6
    · rw [if_pos hv6] at hvlt
      obtain ⟨B, hBc, hvB⟩ := mcS.mp hv6
      obtain ⟨h1m, hc1⟩ := hb₁c; obtain ⟨h2m, hc2⟩ := hb₂c
      have hBn1 : B.1 ≠ b₁ := fun h => by
        have : (6 : Fin 7) = ⟨cb1, by omega⟩ := hBc.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc1)
        have := congrArg Fin.val this; dsimp at this; omega
      have hBn2 : B.1 ≠ b₂ := fun h => by
        have : (6 : Fin 7) = ⟨cb2, by omega⟩ := hBc.symm.trans ((congrArg c7 (Subtype.ext h)).trans hc2)
        have := congrArg Fin.val this; dsimp at this; omega
      have hsub3 : ({B.1, b₁, b₂} : Finset B13) ⊆ L3.filter fun b => v ∈ b := fun b hb => by
        rcases mem_insert.mp hb with rfl | hb'; exact mem_filter.mpr ⟨B.2, hvB⟩
        rcases mem_insert.mp hb' with rfl | hb''; exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₁L, by omega⟩, h1⟩
        rw [mem_singleton.mp hb'']; exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨hb₂L, by omega⟩, h2⟩
      have hd3_ge3 : 3 ≤ (L3.filter fun b => v ∈ b).card := by
        calc 3 = ({B.1, b₁, b₂} : Finset B13).card := by rw [card_insert_of_notMem (by simp [hBn1, hBn2]), card_pair hne12]
          _ ≤ _ := card_le_card hsub3
      omega
    · rw [if_neg hv6] at hvlt; omega
  have hnd_out : ∀ v : Fin 13, v ∉ Vact → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ if v ∈ cS c7 6 then 5 else 6 :=
    fun v hv => by simp only [Vact, mem_filter, mem_univ, true_and, not_lt] at hv; exact hv
  have hnon4 : ∀ (v : Fin 13) (c : Fin 6), v ∈ cS c7 ⟨c.1, by omega⟩ →
      (c.1 = cb1 → v ∉ b₁) → (c.1 = cb2 → v ∉ b₂) →
      (if c.1 = cb1 then 1 else 0) + (if c.1 = cb2 then 1 else 0) < szs c.1 := by
    intro v c hvS hn1 hn2
    obtain ⟨B, hBc, hvB⟩ := mcS.mp hvS
    obtain ⟨h1, hc1⟩ := hb₁c; obtain ⟨h2, hc2⟩ := hb₂c
    have hBne1 : B ≠ ⟨b₁, h1⟩ := fun heq => by
      have hval : B.1 = b₁ := congrArg Subtype.val heq
      have hc : c.1 = cb1 := Fin.mk.inj (hBc.symm.trans ((congrArg c7 heq).trans hc1))
      exact hn1 hc (hval ▸ hvB)
    have hBne2 : B ≠ ⟨b₂, h2⟩ := fun heq => by
      have hval : B.1 = b₂ := congrArg Subtype.val heq
      have hc : c.1 = cb2 := Fin.mk.inj (hBc.symm.trans ((congrArg c7 heq).trans hc2))
      exact hn2 hc (hval ▸ hvB)
    let cls := Finset.univ.filter fun X : ↑L3 => c7 X = ⟨c.1, by omega⟩
    have hBm : B ∈ cls := mem_filter.mpr ⟨mem_univ _, hBc⟩
    have hcard : cls.card = szs c.1 := hsz7 c
    by_cases e1 : c.1 = cb1 <;> by_cases e2 : c.1 = cb2
    · have h1m : (⟨b₁, h1⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_univ _, hc1.trans (Fin.ext e1.symm)⟩
      have h2m : (⟨b₂, h2⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_univ _, hc2.trans (Fin.ext e2.symm)⟩
      have h12 : (⟨b₁, h1⟩ : ↑L3) ≠ ⟨b₂, h2⟩ := fun h => hne12 (congrArg Subtype.val h)
      have h3 : 3 ≤ cls.card := by
        calc 3 = ({B, ⟨b₁, h1⟩, ⟨b₂, h2⟩} : Finset (↑L3)).card := by rw [card_insert_of_notMem (by simp [hBne1, hBne2]), card_pair h12]
          _ ≤ cls.card := card_le_card (fun X hX => by rcases mem_insert.mp hX with rfl | h'; exact hBm; rcases mem_insert.mp h' with rfl | h''; exact h1m; rw [mem_singleton.mp h'']; exact h2m)
      rw [if_pos e1, if_pos e2]; omega
    · have h1m : (⟨b₁, h1⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_univ _, hc1.trans (Fin.ext e1.symm)⟩
      have h2' : 2 ≤ cls.card := (card_pair hBne1).symm.trans_le (card_le_card (fun X hX => by rcases mem_insert.mp hX with rfl | h'; exact hBm; rw [mem_singleton.mp h']; exact h1m))
      rw [if_pos e1, if_neg e2]; omega
    · have h2m : (⟨b₂, h2⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_univ _, hc2.trans (Fin.ext e2.symm)⟩
      have h2' : 2 ≤ cls.card := (card_pair hBne2).symm.trans_le (card_le_card (fun X hX => by rcases mem_insert.mp hX with rfl | h'; exact hBm; rw [mem_singleton.mp h']; exact h2m))
      rw [if_neg e1, if_pos e2]; omega
    · have h1' : 1 ≤ cls.card := card_pos.mpr ⟨B, hBm⟩
      rw [if_neg e1, if_neg e2]; omega
  refine ⟨hVact_disj, hnd_out, fun v hv => ?_⟩
  have hnot12 : ¬ (v ∈ b₁ ∧ v ∈ b₂) := fun h => disjoint_left.mp hVact_disj hv (mem_inter.mpr h)
  set m6 := mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩
  set sl := if v ∈ cS c7 6 then 1 else 0
  set b4 := if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0
  have hd3_eq : (L3.filter fun b => v ∈ b).card = pop6 m6 + sl := by
    rw [sp7_d3_eq_color_count c7 hc7 v, pop6_mask6Of]; simp [sl]; congr 1; ext c; simp
  have hd4_eq : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = if Nat.beq b4 0 then 0 else 1 := by
    rw [hL4_eq]; dsimp only [b4]
    by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
    · exact absurd ⟨h1, h2⟩ hnot12
    · simp [filter_insert, filter_singleton, h1, h2, hne12]
    · simp [filter_insert, filter_singleton, h1, h2, hne12]
    · simp [filter_insert, filter_singleton, h1, h2, hne12]
  have hd2_eq : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 - 2 * (pop6 m6 + sl) - (if Nat.beq b4 0 then 0 else 1) := by
    have hdeg := degI12 L hsize hlin hcov hb4 v
    rw [← hL3_def, hd3_eq, hd4_eq] at hdeg; omega
  refine ⟨hd3_eq, hd4_eq, hd2_eq, ?_⟩
  have hvlt : (if Nat.beq sl 1 then 5 else 6) < 12 - 2 * (pop6 m6 + sl) - (if Nat.beq b4 0 then 0 else 1) := by
    have h := (mem_filter.mp hv).2; rw [hd2_eq] at h
    by_cases hs : v ∈ cS c7 6
    · have hsl : sl = 1 := if_pos hs; rw [if_pos hs] at h; rw [hsl] at h ⊢; exact h
    · have hsl : sl = 0 := if_neg hs; rw [if_neg hs] at h; rw [hsl] at h ⊢; exact h
  have hndisp : Bool.not (Nat.beq sl 1 && Nat.testBit m6 splitNew) = true := by
    by_cases hs : v ∈ cS c7 6
    · have hsl : sl = 1 := if_pos hs
      have htb : Nat.testBit m6 splitNew = false := by
        cases ht : Nat.testBit m6 splitNew
        · rfl
        · have hvm := (testBit_mask6Of (fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) ⟨splitNew, hsp_lt⟩).mp ht
          exact absurd hs (disjoint_left.mp hdisj_sp hvm)
      rw [hsl, htb]; rfl
    · have hsl : sl = 0 := if_neg hs
      rw [hsl]; rfl
  unfold sp7ValidBase; dsimp only
  simp only [Bool.and_eq_true, Nat.blt_eq]
  refine ⟨⟨⟨⟨by dsimp [sl]; split_ifs <;> omega, by dsimp [b4]; split_ifs <;> omega⟩, hvlt⟩, hndisp⟩, ?_⟩
  by_cases h1 : v ∈ b₁
  · have h2 : v ∉ b₂ := fun h => hnot12 ⟨h1, h⟩
    have hb41 : b4 = 1 := if_pos h1
    rw [if_neg (by rw [hb41]; decide)]
    have hcb_eq : (if !Nat.beq cb1 cb2 then (if Nat.beq b4 1 then cb1 else cb2) else cb1) = cb1 := by
      rw [hb41]; by_cases e12 : cb1 = cb2
      · rw [Nat.beq_eq.mpr e12]; rfl
      · have hne : Nat.beq cb1 cb2 = false := Bool.eq_false_iff.mpr (fun h => e12 (Nat.beq_eq.mp h))
        rw [hne]; rfl
    rw [hcb_eq, Bool.and_eq_true, List.all_eq_true]
    obtain ⟨hb1m, hc1⟩ := hb₁c
    refine ⟨(testBit_mask6Of (fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) ⟨cb1, hcb1_lt⟩).mpr (mcS.mpr ⟨⟨b₁, hb1m⟩, hc1, h1⟩), ?_⟩
    intro c hc; simp only [List.mem_range] at hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq]
    by_cases he : c = cb1; exact Or.inl (Or.inl he)
    by_cases ht : Nat.testBit m6 c = true
    · right; exact hnon4 v ⟨c, hc⟩ ((testBit_mask6Of (fun c' : Fin 6 => v ∈ cS c7 ⟨c'.1, by omega⟩) ⟨c, hc⟩).mp ht) (fun h => absurd h he) (fun _ => h2)
    · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr ht))
  · by_cases h2 : v ∈ b₂
    · have hb42 : b4 = 2 := by dsimp [b4]; rw [if_neg h1, if_pos h2]
      rw [if_neg (by rw [hb42]; decide)]
      have hcb_eq : (if !Nat.beq cb1 cb2 then (if Nat.beq b4 1 then cb1 else cb2) else cb1) = cb2 := by
        rw [hb42]; by_cases e12 : cb1 = cb2
        · rw [Nat.beq_eq.mpr e12]; simp [e12]
        · have hne : Nat.beq cb1 cb2 = false := Bool.eq_false_iff.mpr (fun h => e12 (Nat.beq_eq.mp h))
          rw [hne]; rfl
      rw [hcb_eq, Bool.and_eq_true, List.all_eq_true]
      obtain ⟨hb2m, hc2⟩ := hb₂c
      refine ⟨(testBit_mask6Of (fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) ⟨cb2, hcb2_lt⟩).mpr (mcS.mpr ⟨⟨b₂, hb2m⟩, hc2, h2⟩), ?_⟩
      intro c hc; simp only [List.mem_range] at hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq]
      by_cases he : c = cb2; exact Or.inl (Or.inl he)
      by_cases ht : Nat.testBit m6 c = true
      · right; exact hnon4 v ⟨c, hc⟩ ((testBit_mask6Of (fun c' : Fin 6 => v ∈ cS c7 ⟨c'.1, by omega⟩) ⟨c, hc⟩).mp ht) (fun _ => h1) (fun h => absurd h he)
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr ht))
    · have hb40 : b4 = 0 := by dsimp [b4]; rw [if_neg h1, if_neg h2]
      rw [if_pos (by rw [hb40]; decide), List.all_eq_true]
      intro c hc; simp only [List.mem_range] at hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq]
      by_cases ht : Nat.testBit m6 c = true
      · right; exact hnon4 v ⟨c, hc⟩ ((testBit_mask6Of (fun c' : Fin 6 => v ∈ cS c7 ⟨c'.1, by omega⟩) ⟨c, hc⟩).mp ht) (fun _ => h1) (fun _ => h2)
      · exact Or.inl (Bool.eq_false_iff.mpr ht)

private lemma sp7_filter_some_card (Vact : B13) (v0 : Fin 13) (hv0 : v0 ∈ Vact) :
    (Vact.filter fun v => decide (some v0 = some v) = true).card = 1 := by
  have heq : Vact.filter (fun v => decide (some v0 = some v) = true) = {v0} := by
    ext v; simp only [mem_filter, decide_eq_true_eq, Option.some.injEq, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hv0, rfl⟩⟩
  rw [heq, card_singleton]

private lemma sp7_swap_inj (c6 : Fin 6 → Fin 6) (hc6_inj : Function.Injective c6) (a b : Fin 6) :
    Function.Injective (fun i : Fin 6 => if i = a then c6 b else if i = b then c6 a else c6 i) := by
  intro x y hxy; dsimp only at hxy
  split_ifs at hxy <;> have h := hc6_inj hxy <;> subst_vars <;> first | rfl | contradiction

private lemma sp7_all64_spec (P : ℕ → ℕ → ℕ → Bool)
    (h : ((List.range 64).all fun m6 => (List.range 2).all fun sl => (List.range 3).all fun b4 => P m6 sl b4) = true)
    (m6 : ℕ) (hm : m6 < 64) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3) :
    P m6 sl b4 = true := by
  simp only [List.all_eq_true, List.mem_range] at h
  exact h m6 hm sl hs b4 hb

private lemma sp7_pop6_0 (m6 : ℕ) (hm : m6 < 64) (hp : pop6 m6 = 0) : m6 = 0 := by
  have h := sp7_all64_spec (fun m _ _ => !Nat.beq (pop6 m) 0 || Nat.beq m 0) rfl m6 hm 0 (by decide) 0 (by decide)
  rw [hp] at h; simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq] at h; exact h

private lemma sp7_pop6_1_bit (c : ℕ) (hc : c < 6) (m6 : ℕ) (hm : m6 < 64)
    (hp : pop6 m6 = 1) (hb : Nat.testBit m6 c = true) : m6 = 2 ^ c := by
  have hall : ((List.range 6).all fun k => (List.range 64).all fun m =>
      !(Nat.beq (pop6 m) 1 && Nat.testBit m k) || Nat.beq m (2 ^ k)) = true := by rfl
  simp only [List.all_eq_true, List.mem_range] at hall
  have h := hall c hc m6 hm
  rw [hp, hb] at h; simp only [Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or, Nat.beq_eq] at h; exact h

private lemma sp7_rk0_d3 (m6 : ℕ) (hm : m6 < 64) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3)
    (hr : sp7Rank m6 sl b4 = 0) : pop6 m6 + sl = 0 := by
  have h := sp7_all64_spec (fun m s b => !Nat.beq (sp7Rank m s b) 0 || Nat.beq (pop6 m + s) 0) rfl m6 hm sl hs b4 hb
  rw [hr] at h; simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq] at h; exact h

private lemma sp7_colorSupp_card_eq_colWt6 {L3 : Finset B13}
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (cS c3 c).card = cWt6 c3 c := by
  have heq : cS c3 c = (Finset.univ.filter fun B : ↑L3 => c3 B = c).biUnion fun B => B.1 := by
    ext v; simp only [mcS, mem_biUnion, mem_filter, mem_univ, true_and]
  rw [heq, cWt6, card_biUnion]
  intro A hA B hB hne
  rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
  by_contra hne'
  exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)

private lemma sp7_rk_le10 (m6 : ℕ) (hm : m6 < 64) (sl : ℕ) (hs : sl < 2) (b4 : ℕ) (hb : b4 < 3) :
    sp7Rank m6 sl b4 ≤ 10 := by
  have h := sp7_all64_spec (fun m s b => Nat.ble (sp7Rank m s b) 10) rfl m6 hm sl hs b4 hb
  exact Nat.ble_eq.mp h

private def S0:=p [3,6,5,14,87,4]
private def S1:=p [3,3,5,7,87,2]
private def S2:=p [3,4,5,10,87,3]
private def S3:=p [3,65,5,162,84,323,87,48]
private def S4:=p [5,2,84,4,85,4,87,1]
private def S5:=p [84,1,85,1]
private def S6:=p [10,1,48,1,84,2,86,1,88,1]
private def S7:=p [10,1,38,1,84,2,86,1,88,1]
private def S8:=p [15,1,86,1,88,1]
private def S9:=p [10,2,12,2,48,2,84,4,86,4,88,2]
private def S10:=p [10,1,12,1,48,1,84,2,86,2,88,1]
private def S11:=p [17,1,86,1,88,1]
private def S12:=p [10,2,14,2,38,2,84,4,86,4,88,2]
private def S13:=p [10,1,14,1,38,1,84,2,86,2,88,1]
private def S14:=p [19,1,86,1,88,1]
private def S15:=p [10,2,38,2,48,2,84,4,86,4,88,2]
private def S16:=p [10,1,38,1,48,1,84,2,86,2,88,1]
private def S17:=p [1,6,3,12,7,3]
private def S18:=p [7,11,12,4,84,52]
private def S19:=p [10,24,84,24]
private def S20:=p [10,24]
private def S21:=p [3,96,5,672]
private def S22:=p [3,2,7,16,12,42,14,48,84,24]
private def S23:=p [3,12,7,4,12,48,14,48]
private def S24:=p [3,24,7,8,12,16,14,32]
private def S25:=p [3,6,7,2]
private def S26:=p [5,24]
private def S27:=p [3,19,7,17,12,144,14,132,32,132,46,32,84,620]
private def S28:=p [3,15,7,5,12,28,14,8,32,8,84,100]
private def S29:=p [3,15,7,5,12,28,14,8,32,8,84,4]
private def S30:=p [3,8]
private def S31:=p [5,19,7,1,24,1,61,1]
private def S32:=p [3,5,7,1,10,4,12,12,14,14,30,8,84,68]
private def S33:=p [3,5,7,1,10,4,12,12,14,14,30,8,84,20]
private def S34:=p [3,24,7,10,12,8,14,34]
private def S35:=p [7,105]
private def S36:=p [7,945,10,1260,84,3780]
private def S37:=p [10,90,24,1170,84,1260]
private def S38:=p [7,315,10,3780,84,1260]
private def S39:=p [5,210,7,210,59,630]
private def S40:=p [7,1411,10,1212,12,1828,46,1828,84,18915,88,8959]
private def S41:=p [7,1238,12,2442,14,2442,28,606,84,10950,88,798]
private def S42:=p [7,626,10,606,14,606,38,606,63,20,84,5702,88,4470]
private def S43:=p [7,161,10,101,12,271,46,271,84,1692,88,405]
private def S44:=p [7,626,10,606,14,606,38,606,59,20,84,5702,85,4470]
private def S45:=p [3,9918,7,6414,10,11220,12,15384,14,16332,30,9324,48,4212,84,121800]
private def S46:=p [3,9918,7,6414,10,7008,12,15384,14,20544,30,4212,32,9324,84,46200]
private def S47:=p [3,3174,7,1319,10,429,12,1212,14,1212,61,3281]
private def S48:=p [3,313,7,191,12,8,61,244]
private def S49:=p [5,1260]
private def S50:=p [3,83350,7,54251,10,33180,12,33180,14,50037,32,16857,38,16857,84,858786,88,283364]
private def S51:=p [3,4567,7,3621,28,2528,32,3148,40,5676,46,620,48,5056,84,66776,85,29588]
private def S52:=p [84,1260,88,1260]
private def S53:=p [7,2046,12,598,30,2054,42,1456,48,2054,84,49136,85,47066]
private def S54:=p [84,1260,85,1260]
private def S55:=p [3,3780,7,2832,10,1896,12,552,14,3306,32,1410,38,1410,42,1344,84,17940,88,18426]
private def S56:=p [3,16308,7,61104,30,103968,38,9660,42,94308,48,103968,84,444600,85,544680]
private def S57:=p [7,2046,14,2054,30,2054,40,598,42,1456,84,16376,85,47066]
private def S58:=p [3,7572,7,8496,10,22656,14,22656,38,17916,42,4740,84,56640]
private def S59:=p [3,315,7,105]
private def S60:=p [5,1035,7,45,26,45,61,45]
private def S61:=p [3,147000,7,81200,10,814800,12,803600,42,11200,50,814800]
private def S62:=p [3,1953,5,1188,7,657,12,7848,14,7848,32,7848]
private def S63:=p [7,6,10,588,12,588,14,588,84,810,88,1938]
private def S64:=p [10,765,12,540,42,225,50,765,84,450]
private def S65:=p [10,990,12,990,14,990,84,1080,86,450]
private def S66:=p [3,90,10,450,12,450,14,450,84,360]
private def S67:=p [3,405,7,75,10,450,12,450,14,450]
private def S68:=p [3,420]
private def S69:=p [15,4,87,1,88,6]
private def S70:=p [12,1,14,1,30,1,32,1,40,1,48,1,86,4,88,2]
private def S71:=p [10,1,42,1,46,1,86,2,88,1]
private def S72:=p [12,1,32,1,46,1,86,2,88,1]
private def S73:=p [10,1,40,1,46,1,86,2,88,1]
private def S74:=p [7,19,61,48,63,10]
private def S75:=p [3,16,5,192,7,27,12,120,14,120,61,58]
private def S76:=p [3,8,5,48,7,16,12,30,14,18]
private def S77:=p [3,16,5,48,7,20,12,24]
private def S78:=p [3,4,5,8,7,4]
private def S79:=p [3,2160,5,1920,7,1920]
private def S80:=p [3,2,5,8]
private def S81:=p [3,62,5,38,10,9,12,21,14,21,63,36]
private def S82:=p [3,1800,5,480,7,480]
private def S83:=p [1,2,3,8,7,1]
private def S84:=p [1,10,3,22]
private def S85:=p [1,2,3,4]
private def S86:=p [3,62,5,38,10,9,12,21,14,21,61,36]
private def S87:=p [3,15,5,38,84,38,87,11]
private def S88:=p [10,1,50,1,84,1,86,1,88,1]
private def S89:=p [10,1,42,1,84,1,86,1,88,1]
private def S90:=p [10,2,40,2,50,2,84,2,86,4,88,2]
private def S91:=p [10,1,40,1,50,1,84,1,86,2,88,1]
private def S92:=p [10,2,38,2,50,2,84,2,86,4,88,2]
private def S93:=p [10,1,38,1,50,1,84,1,86,2,88,1]
private def S94:=p [10,2,40,2,46,2,84,2,86,4,88,2]
private def S95:=p [10,1,40,1,46,1,84,1,86,2,88,1]
private def S96:=p [10,1,38,1,48,1,84,1,86,2,88,1]
private def S97:=p [7,10,26,12]
private def S98:=p [7,3,34,12,84,12]
private def S99:=p [10,17,34,7,84,24]
private def S100:=p [7,3,10,12,84,12]
private def S101:=p [7,19,61,40,63,18]
private def S102:=p [5,109,7,82,10,322,12,397,14,317,40,46,46,172,88,579]
private def S103:=p [3,6230,5,6930,7,2275,10,9450,14,5985,38,9450,46,3465,85,1575]
private def S104:=p [10,9,12,9,14,11,84,6,88,44]
private def S105:=p [7,1,10,27,12,42,14,48,28,15,84,78,88,123]
private def S106:=p [7,49,10,168,14,224,38,248,40,24,46,72,84,592]
private def S107:=p [7,840,10,7280,12,7280,14,8540,84,26460,88,11900]
private def S108:=p [7,2,12,29,14,37,28,32,40,8,84,126,85,77]
private def S109:=p [5,4,7,4,10,4,14,6,84,126,85,100,88,22]
private def S110:=p [3,12,7,4,12,48,28,40,30,8,32,24,46,48,84,144]
private def S111:=p [3,12,7,4,28,24,30,24,34,24,38,46,40,2,46,42,50,6]
private def S112:=p [3,66,5,32,7,50,38,84,46,60]
private def S113:=p [3,90,5,56,7,62,38,48]
private def S114:=p [5,132,7,2,26,6]
private def S115:=p [3,257,5,136,7,131,10,360,12,360,14,360,84,24,88,508]
private def S116:=p [3,681,5,222,7,301,10,478,12,365,30,209,40,209,42,113,48,699]
private def S117:=p [7,20,10,391,12,325,14,391,88,1246]
private def S118:=p [7,128,10,366,12,554,14,615,84,506,88,883]
private def S119:=p [3,241,7,131,10,436,12,436,14,496,84,1636]
private def S120:=p [7,34,10,790,12,642,14,790,84,1858,88,2870]
private def S121:=p [7,7,12,65,14,78,30,78,84,374,85,271]
private def S122:=p [14,1,84,23,85,22,88,1]
private def S123:=p [3,184,7,112,14,186,30,154,40,148,87,79]
private def S124:=p [3,184,7,112,10,154,12,148,14,186,87,79]
private def S125:=p [3,77,7,42,10,133,12,108,14,133,88,273]
private def S126:=p [3,301,7,151,14,476,30,408,38,68,40,340,84,668]
private def S127:=p [7,12,10,156,12,130,14,156,84,136,85,62,88,462]
private def S128:=p [3,81,7,19,30,138,40,114,48,138]
private def S129:=p [5,132,7,2,10,6]
private def S130:=p [3,13,5,8,7,7,10,24,12,24,14,24,84,24,88,44]
private def S131:=p [3,354,5,298,7,163,10,96,12,69,42,27,50,96,85,219]
private def S132:=p [7,270,10,2430,12,2430,14,2430,32,90,88,7920]
private def S133:=p [3,13,7,11,10,36,12,36,14,36,84,108,88,80]
private def S134:=p [3,4,7,2,10,7,12,7,14,7,84,34]
private def S135:=p [7,9,10,220,12,183,14,183,84,494,88,714]
private def S136:=p [7,16,10,26,12,130,14,130,32,130,84,788,85,586]
private def S137:=p [84,24,85,24]
private def S138:=p [3,1720,7,1400,10,500,12,700,14,700,32,200,87,1240,88,4280]
private def S139:=p [3,115,5,28,7,48,10,142,12,142,14,142]
private def S140:=p [3,144,7,84,10,336,12,276,14,276,88,816]
private def S141:=p [3,33,7,21,12,66,14,66,32,66,84,114,85,6,88,84]
private def S142:=p [7,16,10,156,42,130,50,130,84,164,85,412,88,174]
private def S143:=p [3,3,7,1,10,6,14,6,42,6]
private def S144:=p [10,1,46,1,84,1,86,1,88,1]
private def S145:=p [10,1,40,1,84,1,86,1,88,1]
private def S146:=p [12,2,32,2,46,2,84,2,86,4,88,2]
private def S147:=p [12,1,32,1,46,1,84,1,86,2,88,1]
private def S148:=p [10,1,12,1,46,1,84,1,86,2,88,1]
private def S149:=p [7,8,10,782,28,16,48,16,50,16,84,422,87,8,88,470]
private def S150:=p [3,12150,7,9720,10,44460,84,65610]
private def S151:=p [24,129,88,81]
private def S152:=p [10,129,84,81,88,81]
private def S153:=p [7,5,10,266,12,132,48,13,84,291,85,37]
private def S154:=p [7,26,10,2926,12,1170,84,3284,85,944]
private def S155:=p [10,129,88,81]
private def S156:=p [7,34,10,1596,12,440,84,1930,85,832]
private def S157:=p [10,81,24,48,84,162,85,81]
private def S158:=p [10,129,84,81,85,81]
private def S159:=p [10,129,85,81]
private def S160:=p [7,43,12,81]
private def S161:=p [7,8,10,798,38,32,84,422,87,8,88,470]
private def S162:=p [7,5,10,266,14,132,42,13,84,291,85,37]
private def S163:=p [7,26,10,2926,14,1170,84,3284,85,944]
private def S164:=p [7,34,10,1596,14,440,84,1930,85,832]
private def S165:=p [10,129,14,48,84,162,85,33]
private def S166:=p [7,43,14,81]
private def S167:=p [7,84,61,251,63,1]
private def S168:=p [5,10620,7,9537,12,3610,28,6906,38,8394,46,12004,59,962]
private def S169:=p [5,12351,7,11268,12,3610,28,8731,38,10568,46,14178,59,995]
private def S170:=p [5,419,7,343,10,343,14,372,38,372,59,149,88,407]
private def S171:=p [5,5669,7,4586,12,5690,28,1951,46,5690,59,999]
private def S172:=p [5,7400,7,6317,12,3610,28,3776,38,4254,46,7864,59,1032]
private def S173:=p [5,54,7,54,10,73,14,62,38,62,59,9,84,41,88,52]
private def S174:=p [5,93,7,83,12,110,28,34,46,110,84,45,86,83]
private def S175:=p [5,54,7,54,10,73,12,62,46,62,59,9,84,41,88,52]
private def S176:=p [3,2485,7,1435,14,3828,28,7588,38,2836,87,1372]
private def S177:=p [3,11039,7,4249,14,10604,28,27300,38,15660]
private def S178:=p [3,54880,7,34790,10,294490,12,113050,14,146160,88,304780]
private def S179:=p [3,6601,7,3583,14,11244,28,21416,38,11244,84,13872,88,8204]
private def S180:=p [7,134,10,1512,14,672,38,602,40,6,42,64,84,1044,85,2886]
private def S181:=p [3,68880,7,11200,10,288960,12,29400,14,126840,40,48720,42,48720,84,204960]
private def S182:=p [3,97,7,23,10,60,14,32,61,88]
private def S183:=p [3,105,7,63,61,84]
private def S184:=p [5,1854,7,148,63,222]
private def S185:=p [3,580,7,5600,10,31920,12,31920,14,16560,40,10500,48,25860,87,10140,88,83760]
private def S186:=p [3,1340,5,1584,7,472,30,4260,40,5760,48,5760,85,11688]
private def S187:=p [7,125,10,2343,14,3168,40,3168,88,4854]
private def S188:=p [7,34,10,135,12,145,14,145,30,198,40,288,48,288,84,38,88,660]
private def S189:=p [5,81,7,37,30,504,40,654,48,654,84,681,85,1242]
private def S190:=p [7,236,10,4260,14,5760,40,5760,88,8904]
private def S191:=p [7,46,30,504,40,654,48,654,84,600,85,936]
private def S192:=p [7,22,10,426,40,576,48,576,84,24,88,876]
private def S193:=p [3,39,7,29,10,24,14,96,40,96]
private def S194:=p [3,70,7,37,14,62,40,37]
private def S195:=p [3,105,7,35]
private def S196:=p [3,140]
private def S197:=p [5,379260,7,33320,61,49980]
private def S198:=p [3,1580,7,9100,10,27720,12,45360,14,8340,50,37020,87,9570,88,69240]
private def S199:=p [3,27440,5,21840,7,20860,32,80640,42,136080,50,136080,85,177660]
private def S200:=p [7,526,10,958,14,2784,42,2784,88,4940]
private def S201:=p [3,138,7,1570,10,3511,12,4593,14,4593,32,4181,42,7383,50,7383,88,15936]
private def S202:=p [3,25,7,261,10,1444,12,2158,46,158,48,135,50,1865,84,2028,85,2312]
private def S203:=p [7,286,10,718,12,6,14,1632,42,1626,88,3164]
private def S204:=p [7,92,32,454,42,714,50,714,84,644,85,948]
private def S205:=p [7,20,10,41,12,117,50,117,84,108,88,106]
private def S206:=p [3,37,7,35,10,12,14,96,42,96]
private def S207:=p [3,420,7,238,14,190,42,356]
private def S208:=p [10,1,40,1,50,1,86,2,88,1]
private def S209:=p [10,1,38,1,50,1,86,2,88,1]
private def S210:=p [10,9,12,2,14,1,84,6]
private def S211:=p [7,3,44,3]
private def S212:=p [10,9,14,3,84,6]
private def S213:=p [7,19,61,52,63,6]
private def S214:=p [7,16,10,36,28,6,38,48,46,48,84,84]
private def S215:=p [3,28,7,18,10,72,38,84,46,84,87,13,88,34]
private def S216:=p [3,94,7,58,14,232,28,232,38,264,87,40]
private def S217:=p [3,614,7,286,12,1465,28,1266,46,1465]
private def S218:=p [3,88,7,64,10,360,12,256,38,164,46,420,88,560]
private def S219:=p [3,192,7,96,14,480,28,432,38,480,84,384]
private def S220:=p [34,6,38,7,46,7,84,8,85,2,88,8]
private def S221:=p [3,39,7,13,10,54,38,66,46,66]
private def S222:=p [3,318,7,114,38,84,46,84,61,408]
private def S223:=p [3,12,7,7,61,10]
private def S224:=p [3,16,5,912,7,100]
private def S225:=p [3,53,7,85,10,165,12,165,14,165,34,102,87,101,88,731]
private def S226:=p [3,320,7,700,10,2520,12,2520,14,1200,34,840,48,1320,87,960,88,4560]
private def S227:=p [3,986,5,636,7,397,10,450,12,855,30,405,48,855]
private def S228:=p [7,26,10,340,12,208,14,208,88,1204]
private def S229:=p [3,4,7,14,10,96,12,96,14,96,34,32,84,64,88,242]
private def S230:=p [3,23,7,17,10,83,12,92,34,35,48,92,84,207,85,81]
private def S231:=p [7,2,10,24,12,16,14,16,84,22,88,70]
private def S232:=p [7,10,12,72,14,72,30,43,34,53,84,204,85,198]
private def S233:=p [14,1,30,3,40,1,84,13,85,19]
private def S234:=p [3,9,7,3,14,24,30,32,40,24,84,28]
private def S235:=p [3,26,7,9,14,11,30,22,40,11]
private def S236:=p [3,11,7,5]
private def S237:=p [3,21,7,17,10,88,12,88,14,88,88,54]
private def S238:=p [3,986,5,636,7,397,10,450,12,855,32,405,50,855]
private def S239:=p [7,26,10,292,12,184,14,184,88,1060]
private def S240:=p [7,4,10,26,12,26,14,26,34,6,84,8,88,62]
private def S241:=p [3,87,7,67,10,301,12,312,14,312,34,11,84,549,85,63]
private def S242:=p [7,10,10,43,14,72,34,53,42,72,84,204,85,198]
private def S243:=p [7,3,10,3,12,4,52,4,84,70,85,76]
private def S244:=p [3,15,7,13,10,96,12,96,50,72,52,24,84,36]
private def S245:=p [3,105,7,35,10,90,12,42,50,42]
private def S246:=p [3,6,5,15,84,15,87,4]
private def S247:=p [84,1,85,1,89,1]
private def S248:=p [32,1,48,1,84,1,86,1,88,1]
private def S249:=p [32,1,38,1,84,1,86,1,88,1]
private def S250:=p [15,5,84,5,87,1,88,7]
private def S251:=p [10,1,12,1,30,1,40,1,48,1,50,1,84,1,86,3,88,1]
private def S252:=p [12,1,32,1,48,1,84,1,86,2,88,1]
private def S253:=p [10,1,12,1,30,1,40,1,48,1,50,1,84,2,86,4,88,2]
private def S254:=p [10,2,38,2,48,2,84,2,86,4,88,2]
private def S255:=p [7,81,83,180]
private def S256:=p [3,1]
private def S257:=p [7,19,38,4,84,52]
private def S258:=p [7,19,59,46,61,6,63,6]
private def S259:=p [5,6,7,14,10,8,12,42,14,54,36,6,84,34]
private def S260:=p [3,3,7,1,10,4,12,12,14,24,32,2]
private def S261:=p [3,216,7,72,12,480,14,96,61,288]
private def S262:=p [3,324,7,108,12,144,61,432]
private def S263:=p [5,13,33,11]
private def S264:=p [3,3,7,1,10,12,12,52,14,32,32,12,84,84]
private def S265:=p [3,72,7,24,10,108,12,672,14,480,32,180]
private def S266:=p [3,24,7,8,12,14,14,34]
private def S267:=p [5,11,7,1,33,9]
private def S268:=p [3,153,7,114,10,54,12,120,14,240,38,120,50,60,84,1212,88,642]
private def S269:=p [3,265,5,361,7,146,10,5,12,141,14,141,61,47,85,183,88,186]
private def S270:=p [7,10,12,136,14,198,52,4,84,646,88,1258]
private def S271:=p [7,124,12,388,14,388,50,61,84,1104,88,884]
private def S272:=p [7,78,12,120,38,120,50,294,52,6,84,1164,85,1524]
private def S273:=p [7,10,12,136,14,202,84,802,88,1258]
private def S274:=p [7,9,12,35,50,39,84,128,88,18]
private def S275:=p [7,1,12,8,38,3,48,3,50,12,84,62,88,66]
private def S276:=p [3,9,7,9,12,26,14,30,84,68]
private def S277:=p [3,24,7,10,12,18,14,24]
private def S278:=p [32,1,40,1,84,1,86,1,88,1]
private def S279:=p [12,2,32,2,48,2,84,2,86,4,88,2]
private def S280:=p [14,1,32,1,38,1,84,1,86,2,88,1]
private def S281:=p [7,19,59,30,61,14,63,14]
private def S282:=p [5,18,7,14,10,2,12,48,14,48,84,34]
private def S283:=p [3,96,5,96,10,96,12,612,14,444,32,96]
private def S284:=p [3,216,7,72,12,204,14,372,61,288]
private def S285:=p [3,5,7,2,14,4,61,6]
private def S286:=p [3,10,7,9,14,8,61,2]
private def S287:=p [5,7,7,2,33,9]
private def S288:=p [3,78,5,33,7,37,10,61,12,72,14,72,48,72,84,173,88,198]
private def S289:=p [3,778,5,736,7,338,10,156,12,375,14,443]
private def S290:=p [7,10,12,160,14,160,40,38,48,236,88,948]
private def S291:=p [7,67,12,183,14,239,42,127,46,127,52,127,84,506,88,761]
private def S292:=p [3,57,7,31,12,114,48,192,50,18,84,704,85,260]
private def S293:=p [7,6,12,96,14,96,48,96,84,70,88,470]
private def S294:=p [14,6,40,3,84,18,88,13]
private def S295:=p [40,3,48,6,84,5,85,13]
private def S296:=p [3,11,7,5,12,12,14,20,42,4,46,4,52,4,84,20]
private def S297:=p [3,5880,7,1960,14,420,36,3780]
private def S298:=p [3,284,5,112,7,92,10,240,12,240,14,240,84,528,88,496]
private def S299:=p [3,1389,5,1012,7,475,10,576,12,576,14,576]
private def S300:=p [3,8,12,92,14,198,38,24,40,24,88,404]
private def S301:=p [7,22,12,244,14,366,40,120,46,120,84,676,88,818]
private def S302:=p [3,21,7,3,12,74,50,106,84,384,85,180]
private def S303:=p [12,1200,14,3000,38,480,40,480,84,1680,88,6000]
private def S304:=p [14,6,40,2,42,2,44,2,46,2,84,20,88,10]
private def S305:=p [12,4,14,4,44,2,46,2,48,2,84,10,85,10]
private def S306:=p [3,1410,7,630,14,1260,42,1260,87,660,88,3240]
private def S307:=p [3,196,5,40,7,58,10,93,12,100,14,100,30,7]
private def S308:=p [3,14,7,2,14,36,42,24,88,40]
private def S309:=p [3,81,7,43,14,624,40,184,42,312,44,104,46,184,84,312,88,980]
private def S310:=p [3,1,14,6,38,1,42,4,48,1,85,8]
private def S311:=p [3,5880,7,1120,14,1680,36,5040]
private def S312:=p [3,12,7,3]
private def S313:=p [14,1,30,1,84,1,86,1,88,1]
private def S314:=p [12,1,30,1,84,1,86,1,88,1]
private def S315:=p [12,2,14,2,30,2,84,2,86,4,88,2]
private def S316:=p [12,1,14,1,30,1,32,1,40,1,48,1,84,2,86,4,88,2]
private def S317:=p [10,2,14,2,38,2,84,2,86,4,88,2]
private def S318:=p [12,1,14,1,32,1,84,1,86,2,88,1]
private def S319:=p [14,1,30,1,38,1,84,1,86,2,88,1]
private def S320:=p [12,1,14,1,30,1,84,1,86,2,88,1]
private def S321:=p [7,280,83,26880]
private def S322:=p [7,3640,83,16800]
private def S323:=p [5,6,7,14,10,14,12,48,14,48,84,22]
private def S324:=p [3,4,5,12,7,23,12,36,14,36,36,6]
private def S325:=p [3,4,5,4,7,9,12,4,14,4,36,10]
private def S326:=p [3,20,5,12,7,31,36,30]
private def S327:=p [3,28,5,12,7,35,36,6]
private def S328:=p [3,24,5,72,7,180,12,312,14,408,38,48,42,48,84,456]
private def S329:=p [3,14,7,14,12,22,14,32]
private def S330:=p [3,26,7,14,14,18]
private def S331:=p [3,40,5,48,7,176,12,372,14,360,84,384]
private def S332:=p [3,14,7,16,12,18,14,30]
private def S333:=p [3,26,7,16,14,12]
private def S334:=p [3,5,7,3]
private def S335:=p [10,1,14,1,42,1,86,2,88,1]
private def S336:=p [10,1,14,1,38,1,86,2,88,1]
private def S337:=p [7,1]
private def S338:=p [7,19,61,14,63,44]
private def S339:=p [5,102,7,45,12,225,14,192,50,33,84,342]
private def S340:=p [3,47,5,120,7,40,12,264,14,234]
private def S341:=p [3,95,5,192,7,64,12,264,14,18]
private def S342:=p [3,26,5,48,7,16,12,12]
private def S343:=p [3,2340,5,2640,7,1380]
private def S344:=p [3,4,5,12,7,1]
private def S345:=p [3,8,7,24,12,18,14,18,42,6,46,6,84,96]
private def S346:=p [3,14,7,22,12,18,14,12]
private def S347:=p [3,4,7,4]
private def S348:=p [3,2,5,7]
private def S349:=p [3,7,7,17,42,33,50,24,52,9,84,60]
private def S350:=p [3,14,7,20,42,24,50,12]
private def S351:=p [3,26,7,20]
private def S352:=p [3,9,7,7]
private def p115_sz6:ℕ→ℕ | 0=>3 | 1=>3 | 2=>3 | 3=>2 | 4=>1 | 5=>1 | _=>0
private def p115_ws6:ℕ→ℕ | 0=>11 | 1=>9 | 2=>9 | 3=>6 | 4=>3 | 5=>3 | _=>0
private def p115_n46:ℕ→ℕ | 0=>2 | 1=>0 | 2=>0 | 3=>0 | 4=>0 | 5=>0 | _=>0
private def p115_ord:ℕ→ℕ | 0=>0 | 1=>1 | 2=>2 | 3=>3 | 4=>4 | 5=>5 | _=>0
private def p115_sz7:ℕ→ℕ | 0=>3 | 1=>3 | 2=>3 | 3=>1 | 4=>1 | 5=>1 | _=>0
private def p115_ws7:ℕ→ℕ | 0=>11 | 1=>9 | 2=>9 | 3=>3 | 4=>3 | 5=>3 | _=>0
private def p115_ordF : Fin 6 → Fin 6 | 0=>0 | 1=>1 | 2=>2 | 3=>3 | 4=>4 | 5=>5
private def p115_m0_r:List K7TRow:=[⟨0,0,0,5,0,0,true,63,3,1,0,1,0,3,0,3,24,3,1,2,24,9,2,7,24,9,3,6,24,9,4,5,24⟩,⟨1,0,0,4,2,0,false,61,5,1,0,1,24,0,0,0,0,2,0,2,0,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,4,0,false,59,3,1,0,1,24,2,0,2,0,0,0,0,0,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,8,0,false,55,3,1,0,1,24,2,0,2,0,2,1,1,24,0,0,0,0,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,16,0,false,47,3,1,0,1,24,2,0,2,0,2,1,1,24,7,2,5,24,0,0,0,0,7,3,4,24⟩,⟨1,0,0,4,32,0,false,31,3,1,0,1,22,2,0,2,2,2,1,1,24,7,2,5,24,7,3,4,24,0,0,0,0⟩,⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,24,2,0,2,0,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨2,0,0,2,6,0,false,57,0,1,0,1,24,0,0,0,0,0,0,0,0,5,1,4,0,5,1,4,15,5,1,4,9⟩,⟨2,0,0,2,10,0,false,53,5,1,0,1,24,0,0,0,0,1,0,1,0,0,0,0,0,5,1,4,15,5,1,4,9⟩,⟨2,0,0,2,18,0,false,45,5,1,0,1,24,0,0,0,0,1,0,1,0,5,1,4,16,0,0,0,0,5,1,4,8⟩,⟨2,0,0,2,34,0,false,29,5,1,0,1,24,0,0,0,0,1,0,1,0,5,1,4,16,5,1,4,8,0,0,0,0⟩,⟨2,0,0,2,12,0,false,51,3,1,0,1,24,1,0,1,0,0,0,0,0,0,0,0,0,5,1,4,9,5,1,4,15⟩,⟨2,0,0,2,20,0,false,43,3,1,0,1,24,1,0,1,0,0,0,0,0,5,1,4,16,0,0,0,0,5,1,4,8⟩,⟨2,0,0,2,36,0,false,27,3,1,0,1,24,1,0,1,0,0,0,0,0,5,1,4,16,5,1,4,8,0,0,0,0⟩,⟨2,0,0,2,24,0,false,39,7,1,0,1,24,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,5,1,4,24⟩,⟨2,0,0,2,40,0,false,23,7,1,0,1,24,1,0,1,0,1,0,1,0,0,0,0,0,5,1,4,24,0,0,0,0⟩,⟨2,0,0,2,48,0,false,15,7,1,0,1,24,1,0,1,0,1,0,1,0,5,1,4,24,0,0,0,0,0,0,0,0⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,16,5,1,4,17,5,1,4,15⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,16,5,1,4,15,5,1,4,15⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,2,1,0,1,0,0,0,0,0,5,1,4,24,5,1,4,22⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,24,0,0,0,0,5,1,4,22⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,22,5,1,4,24,0,0,0,0⟩,⟨1,0,1,5,0,0,false,63,3,1,0,1,24,2,0,2,0,2,1,1,24,7,2,5,24,7,3,4,24,7,4,3,24⟩,⟨2,0,1,3,2,0,false,61,5,1,0,1,24,0,0,0,0,1,0,1,0,5,1,4,16,5,2,3,10,5,2,3,22⟩,⟨2,0,1,3,4,0,false,59,3,1,0,1,24,1,0,1,0,0,0,0,0,5,1,4,16,5,2,3,24,5,2,3,8⟩,⟨2,0,1,3,16,0,false,47,7,1,0,1,24,1,0,1,0,1,0,1,0,5,1,4,24,0,0,0,0,5,2,3,24⟩,⟨2,0,1,3,32,0,false,31,7,1,0,1,24,1,0,1,0,1,0,1,0,5,1,4,24,5,2,3,24,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,24,5,2,3,24,5,2,3,22⟩,⟨3,0,1,1,6,0,false,57,0,1,0,1,24,0,0,0,0,0,0,0,0,3,0,3,0,3,0,3,0,3,0,3,0⟩,⟨3,0,1,1,18,0,false,45,0,1,0,1,24,0,0,0,0,1,0,1,0,3,0,3,0,0,0,0,0,3,0,3,0⟩,⟨3,0,1,1,34,0,false,29,0,1,0,1,24,0,0,0,0,1,0,1,0,3,0,3,0,3,0,3,0,0,0,0,0⟩,⟨3,0,1,1,20,0,false,43,0,1,0,1,24,1,0,1,0,0,0,0,0,3,0,3,0,0,0,0,0,3,0,3,0⟩,⟨3,0,1,1,36,0,false,27,0,1,0,1,24,1,0,1,0,0,0,0,0,3,0,3,0,3,0,3,0,0,0,0,0⟩,⟨3,0,1,1,48,0,false,15,0,1,0,1,24,1,0,1,0,1,0,1,0,3,0,3,0,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,0,3,0,3,9,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,5,0,false,58,0,0,0,0,0,1,0,1,2,0,0,0,0,3,0,3,7,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,17,0,false,46,0,0,0,0,0,1,0,1,2,1,0,1,0,3,0,3,10,0,0,0,0,3,0,3,12⟩,⟨3,0,1,1,33,0,false,30,0,0,0,0,0,1,0,1,2,1,0,1,0,3,0,3,10,3,0,3,12,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,1,1,0,1,0,6,1,5,24,6,2,4,24,6,2,4,23⟩,⟨2,1,0,1,3,1,false,60,0,0,0,0,0,0,0,0,0,1,0,1,0,4,0,4,9,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,5,1,false,58,0,0,0,0,0,1,0,1,1,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,9,1,false,54,0,0,0,0,0,1,0,1,2,1,0,1,0,0,0,0,0,4,0,4,8,4,0,4,14⟩,⟨2,1,0,1,17,1,false,46,0,0,0,0,0,1,0,1,2,1,0,1,0,4,0,4,10,0,0,0,0,4,0,4,13⟩,⟨2,1,0,1,33,1,false,30,0,0,0,0,0,1,0,1,2,1,0,1,0,4,0,4,14,4,0,4,8,0,0,0,0⟩,⟨2,1,1,2,1,1,false,62,6,0,0,0,0,1,0,1,2,1,0,1,0,4,1,3,16,4,1,3,15,4,1,3,15⟩]
private def p115_m0_t:ℕ→ℕ→ℕ→Bool→ℕ | 0,0,0,true=>0 | 2,0,0,false=>1 | 4,0,0,false=>2 | 8,0,0,false=>3 | 16,0,0,false=>4 | 32,0,0,false=>5 | 1,0,0,false=>6 | 6,0,0,false=>7 | 10,0,0,false=>8 | 18,0,0,false=>9 | 34,0,0,false=>10 | 12,0,0,false=>11 | 20,0,0,false=>12 | 36,0,0,false=>13 | 24,0,0,false=>14 | 40,0,0,false=>15 | 48,0,0,false=>16 | 3,0,0,false=>17 | 5,0,0,false=>18 | 9,0,0,false=>19 | 17,0,0,false=>20 | 33,0,0,false=>21 | 0,1,0,false=>22 | 2,1,0,false=>23 | 4,1,0,false=>24 | 16,1,0,false=>25 | 32,1,0,false=>26 | 1,1,0,false=>27 | 6,1,0,false=>28 | 18,1,0,false=>29 | 34,1,0,false=>30 | 20,1,0,false=>31 | 36,1,0,false=>32 | 48,1,0,false=>33 | 3,1,0,false=>34 | 5,1,0,false=>35 | 17,1,0,false=>36 | 33,1,0,false=>37 | 1,0,1,false=>38 | 1,0,2,false=>38 | 3,0,1,false=>39 | 3,0,2,false=>39 | 5,0,1,false=>40 | 5,0,2,false=>40 | 9,0,1,false=>41 | 9,0,2,false=>41 | 17,0,1,false=>42 | 17,0,2,false=>42 | 33,0,1,false=>43 | 33,0,2,false=>43 | 1,1,1,false=>44 | 1,1,2,false=>44 | _,_,_,_=>0
private def p115_m0_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S3 | 5=>S4 | 13=>S5 | _=>[]
private def p115_m0_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,6,2=>S6 | 2,6,2=>S7 | 3,6,2=>S8 | 3,6,3=>S9 | 3,6,4=>S10 | 3,6,5=>S10 | 3,7,2=>S8 | 3,7,3=>S10 | 4,6,2=>S11 | 4,6,3=>S12 | 4,6,4=>S13 | 4,6,5=>S13 | 4,7,2=>S11 | 4,7,3=>S13 | 5,6,2=>S14 | 5,6,3=>S15 | 5,6,4=>S16 | 5,6,5=>S16 | 5,7,2=>S14 | 5,7,3=>S16 | _,_,_=>[]
private def p115_m0_c:ℕ→ℕ→FastCap | 1,1=>Fu 24 S17 | 1,2=>Fu 2 S18 | 2,1=>Fu 1 S19 | 2,2=>Fu 1 S20 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 60 S21 | 3,4=>Fu 6 S22 | 3,5=>Fu 6 S23 | 3,6=>Fu 6 S24 | 3,7=>Fu 1 S25 | 3,8=>Fu 1 S25 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S26 | 4,4=>Fu 16 S27 | 4,5=>Fu 4 S28 | 4,6=>Fu 4 S29 | 4,7=>Fu 1 S25 | 4,8=>Fu 1 S30 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S31 | 5,4=>Fu 2 S32 | 5,5=>Fu 2 S33 | 5,6=>Fu 6 S34 | 5,7=>Fu 1 S25 | 5,8=>Fu 1 S30 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m0_sig:checkSP7SigTableFast p115_m0_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 1 5 (sp7ValidStd 3 0 0 0 p115_sz7) p115_m0_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m0_fl:checkFlowTable 6 p115_m0_r.length 24 (fun i=>(p115_m0_r.getD i sp7Dflt).nd) (fun i c=>(p115_m0_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m0_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m0_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m0_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m0_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m0_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m0_cap:checkAllCapFast p115_m0_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m0_h p115_m0_i p115_m0_c=true:=by rfl
private def p115_m1_r:List K7TRow:=[⟨1,0,0,4,2,0,false,60,0,0,0,0,0,0,0,0,0,2,0,2,1260,7,1,6,1260,7,2,5,1260,7,3,4,1260⟩,⟨1,0,0,4,4,0,false,58,0,0,0,0,0,2,0,2,1260,0,0,0,0,7,1,6,1260,7,2,5,1260,7,3,4,1260⟩,⟨1,0,0,4,8,0,false,54,0,0,0,0,0,2,0,2,1260,2,1,1,1260,0,0,0,0,7,2,5,1260,7,3,4,1260⟩,⟨1,0,0,4,16,0,false,46,0,0,0,0,0,2,0,2,1260,2,1,1,1260,7,2,5,1260,0,0,0,0,7,3,4,1260⟩,⟨1,0,0,4,32,0,false,30,0,0,0,0,0,2,0,2,1260,2,1,1,1260,7,2,5,1260,7,3,4,1260,0,0,0,0⟩,⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,945,2,0,2,315,7,1,6,1260,7,2,5,1260,7,3,4,1260⟩,⟨2,0,0,2,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,1159,5,1,4,1181,5,1,4,180⟩,⟨2,0,0,2,10,0,false,52,0,0,0,0,0,0,0,0,0,1,0,1,90,0,0,0,0,5,1,4,1260,5,1,4,1170⟩,⟨2,0,0,2,18,0,false,44,0,0,0,0,0,0,0,0,0,1,0,1,90,5,1,4,1260,0,0,0,0,5,1,4,1170⟩,⟨2,0,0,2,34,0,false,28,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,1260,5,1,4,1260,0,0,0,0⟩,⟨2,0,0,2,12,0,false,50,0,0,0,0,0,1,0,1,90,0,0,0,0,0,0,0,0,5,1,4,1260,5,1,4,1170⟩,⟨2,0,0,2,20,0,false,42,0,0,0,0,0,1,0,1,90,0,0,0,0,5,1,4,1260,0,0,0,0,5,1,4,1170⟩,⟨2,0,0,2,36,0,false,26,0,0,0,0,0,1,0,1,56,0,0,0,0,5,1,4,1260,5,1,4,1204,0,0,0,0⟩,⟨2,0,0,2,24,0,false,38,6,0,0,0,0,1,0,1,315,1,0,1,945,0,0,0,0,0,0,0,0,5,1,4,1260⟩,⟨2,0,0,2,40,0,false,22,6,0,0,0,0,1,0,1,315,1,0,1,945,0,0,0,0,5,1,4,1260,0,0,0,0⟩,⟨2,0,0,2,48,0,false,14,6,0,0,0,0,1,0,1,315,1,0,1,945,5,1,4,1260,0,0,0,0,0,0,0,0⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,1159,5,1,4,1181,5,1,4,180⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,86,0,0,0,0,5,1,4,1073,5,1,4,1181,5,1,4,180⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,90,1,0,1,0,0,0,0,0,5,1,4,1260,5,1,4,1170⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,90,1,0,1,0,5,1,4,1260,0,0,0,0,5,1,4,1170⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,56,1,0,1,0,5,1,4,1260,5,1,4,1204,0,0,0,0⟩,⟨1,0,1,5,0,0,false,62,0,0,0,0,0,2,0,2,1260,2,1,1,1260,7,2,5,1260,7,3,4,1260,7,4,3,1260⟩,⟨1,0,1,4,0,0,true,62,6,0,0,0,0,2,0,2,315,2,0,2,945,7,1,6,1260,7,2,5,1260,7,3,4,1260⟩,⟨2,0,1,3,2,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,90,5,1,4,1260,5,2,3,1260,5,2,3,1170⟩,⟨2,0,1,3,4,0,false,58,0,0,0,0,0,1,0,1,90,0,0,0,0,5,1,4,1260,5,2,3,1260,5,2,3,1170⟩,⟨2,0,1,3,16,0,false,46,6,0,0,0,0,1,0,1,315,1,0,1,945,5,1,4,1260,0,0,0,0,5,2,3,1260⟩,⟨2,0,1,3,32,0,false,30,6,0,0,0,0,1,0,1,245,1,0,1,1015,5,1,4,1260,5,2,3,1260,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,90,1,0,1,0,5,1,4,1260,5,2,3,1260,5,2,3,1170⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,3,0,3,0⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,0,0,0,0,3,0,3,630⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,0,0,0,0,3,0,3,630⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,1260,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,3,0,3,0⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,3,0,3,0⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,0,0,0,0,3,0,3,630⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,630,3,0,3,630,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,0,1,0,1,0,6,1,5,1260,6,2,4,1260,6,2,4,1260⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,540,4,0,4,630,4,0,4,90⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,540,4,0,4,630,4,0,4,90⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,630,4,0,4,630⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,630,0,0,0,0,4,0,4,630⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,630,4,0,4,630,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,947,4,1,3,763,4,1,3,810⟩]
private def p115_m1_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 8,0,0,false=>2 | 16,0,0,false=>3 | 32,0,0,false=>4 | 1,0,0,false=>5 | 6,0,0,false=>6 | 10,0,0,false=>7 | 18,0,0,false=>8 | 34,0,0,false=>9 | 12,0,0,false=>10 | 20,0,0,false=>11 | 36,0,0,false=>12 | 24,0,0,false=>13 | 40,0,0,false=>14 | 48,0,0,false=>15 | 3,0,0,false=>16 | 5,0,0,false=>17 | 9,0,0,false=>18 | 17,0,0,false=>19 | 33,0,0,false=>20 | 0,1,0,false=>21 | 0,1,0,true=>22 | 2,1,0,false=>23 | 4,1,0,false=>24 | 16,1,0,false=>25 | 32,1,0,false=>26 | 1,1,0,false=>27 | 6,1,0,false=>28 | 18,1,0,false=>29 | 34,1,0,false=>30 | 20,1,0,false=>31 | 36,1,0,false=>32 | 48,1,0,false=>33 | 3,1,0,false=>34 | 5,1,0,false=>35 | 17,1,0,false=>36 | 33,1,0,false=>37 | 1,0,1,false=>38 | 1,0,2,false=>38 | 3,0,1,false=>39 | 3,0,2,false=>39 | 5,0,1,false=>40 | 5,0,2,false=>40 | 9,0,1,false=>41 | 9,0,2,false=>41 | 17,0,1,false=>42 | 17,0,2,false=>42 | 33,0,1,false=>43 | 33,0,2,false=>43 | 1,1,1,false=>44 | 1,1,2,false=>44 | _,_,_,_=>0
private def p115_m1_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S3 | 5=>S4 | 13=>S5 | _=>[]
private def p115_m1_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,6,2=>S6 | 2,6,2=>S7 | 3,6,2=>S8 | 3,6,3=>S9 | 3,6,4=>S10 | 3,6,5=>S10 | 3,7,2=>S8 | 3,7,3=>S10 | 4,6,2=>S11 | 4,6,3=>S12 | 4,6,4=>S13 | 4,6,5=>S13 | 4,7,2=>S11 | 4,7,3=>S13 | 5,6,2=>S14 | 5,6,3=>S15 | 5,6,4=>S16 | 5,6,5=>S16 | 5,7,2=>S14 | 5,7,3=>S16 | _,_,_=>[]
private def p115_m1_c:ℕ→ℕ→FastCap | 1,1=>Fu 1 S35 | 1,2=>Fu 4 S36 | 2,1=>Fu 1 S37 | 2,2=>Fu 4 S38 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 1 S39 | 3,4=>Fb (fun | 6,6=>(12,139,S40) | 6,7=>(6,0,S41) | 7,5=>(6,0,S42) | 7,6=>(1,0,S43) | 8,5=>(6,0,S44) | _,_=>(0,0,[])) | 3,5=>Fu 60 S45 | 3,6=>Fu 60 S46 | 3,7=>Fu 12 S47 | 3,8=>Fu 1 S48 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S49 | 4,4=>Fb (fun | 6,6=>(420,31273,S50) | 6,7=>(32,3148,S51) | 7,5=>(1,0,S52) | 7,6=>(26,3069,S53) | 8,5=>(1,0,S54) | _,_=>(0,0,[])) | 4,5=>Fb (fun | 6,6=>(24,1653,S55) | 6,7=>(420,48108,S56) | 7,6=>(26,3069,S57) | _,_=>(0,0,[])) | 4,6=>Fu 60 S58 | 4,7=>Fu 1 S59 | 4,8=>Fu 1 S59 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S60 | 5,4=>Fb (fun | 6,6=>(1260,105000,S61) | 6,7=>(13,1188,S62) | 7,5=>(2,99,S63) | 7,6=>(1,45,S64) | 8,5=>(1,45,S65) | _,_=>(0,0,[])) | 5,5=>Fu 1 S66 | 5,6=>Fu 2 S67 | 5,7=>Fu 1 S59 | 5,8=>Fu 1 S68 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m1_sig:checkSP7SigTableFast p115_m1_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 1 p115_sz7) p115_m1_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m1_fl:checkFlowTable 6 p115_m1_r.length 1260 (fun i=>(p115_m1_r.getD i sp7Dflt).nd) (fun i c=>(p115_m1_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m1_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m1_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m1_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m1_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m1_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m1_cap:checkAllCapFast p115_m1_r 85 13 2 1260 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m1_h p115_m1_i p115_m1_c=true:=by rfl
private def p115_m2_r:List K7TRow:=[⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,9,3,0,3,9⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,0,0,0,0,3,0,3,12⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,3,0,3,12,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,0,0,0,0,3,0,3,12⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,3,0,3,12,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,9,3,0,3,9⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,9,3,0,3,9⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,0,0,0,0,3,0,3,12⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,12,3,0,3,12,0,0,0,0⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,9,4,0,4,9⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,9,4,0,4,9⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,0,0,0,0,4,0,4,12⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,20,4,1,3,14,4,1,3,14⟩]
private def p115_m2_t:ℕ→ℕ→ℕ→Bool→ℕ | 6,1,0,false=>0 | 18,1,0,false=>1 | 34,1,0,false=>2 | 20,1,0,false=>3 | 36,1,0,false=>4 | 48,1,0,false=>5 | 3,1,0,false=>6 | 5,1,0,false=>7 | 17,1,0,false=>8 | 33,1,0,false=>9 | 3,0,1,false=>10 | 3,0,2,false=>10 | 5,0,1,false=>11 | 5,0,2,false=>11 | 9,0,1,false=>12 | 9,0,2,false=>12 | 17,0,1,false=>13 | 17,0,2,false=>13 | 33,0,1,false=>14 | 33,0,2,false=>14 | 1,1,1,false=>15 | 1,1,2,false=>15 | _,_,_,_=>0
private def p115_m2_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S2 | _=>[]
private def p115_m2_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S8 | 3,5,5=>S70 | 3,6,2=>S8 | 3,6,3=>S8 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S71 | 4,5,5=>S72 | 4,6,2=>S11 | 4,6,3=>S11 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S14 | 5,5,5=>S73 | 5,6,2=>S14 | 5,6,3=>S14 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m2_c:ℕ→ℕ→FastCap | 1,1=>Fu 1 [] | 1,2=>Fu 1 [] | 2,1=>Fu 1 [] | 2,2=>Fu 1 [] | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S74 | 3,4=>Fu 24 S75 | 3,5=>Fu 6 S76 | 3,6=>Fu 6 S77 | 3,7=>Fu 1 S78 | 3,8=>Fu 420 S79 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S80 | 4,4=>Fu 19 S81 | 4,5=>Fu 420 S82 | 4,6=>Fu 2 S83 | 4,7=>Fu 6 S84 | 4,8=>Fu 1 S85 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S80 | 5,4=>Fu 19 S86 | 5,5=>Fu 420 S82 | 5,6=>Fu 2 S83 | 5,7=>Fu 6 S84 | 5,8=>Fu 1 S85 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m2_sig:checkSP7SigTableFast p115_m2_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 10 p115_sz7) p115_m2_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m2_fl:checkFlowTable 6 p115_m2_r.length 24 (fun i=>(p115_m2_r.getD i sp7Dflt).nd) (fun i c=>(p115_m2_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m2_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m2_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m2_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m2_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m2_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m2_cap:checkAllCapFast p115_m2_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 false) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 false) p115_m2_h p115_m2_i p115_m2_c=true:=by rfl
private def p115_m3_r:List K7TRow:=[⟨1,0,0,4,2,0,false,60,0,0,0,0,0,0,0,0,0,2,0,2,24,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,4,0,false,58,0,0,0,0,0,2,0,2,24,0,0,0,0,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,8,0,false,54,0,0,0,0,0,2,0,2,24,2,1,1,24,0,0,0,0,7,2,5,24,7,3,4,24⟩,⟨1,0,0,4,16,0,false,46,0,0,0,0,0,2,0,2,24,2,1,1,24,7,2,5,24,0,0,0,0,7,3,4,24⟩,⟨1,0,0,4,32,0,false,30,0,0,0,0,0,2,0,2,24,2,1,1,24,7,2,5,24,7,3,4,24,0,0,0,0⟩,⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,12,2,0,2,12,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,3,2,0,true,60,0,0,0,0,0,0,0,0,0,2,0,2,0,7,1,6,24,7,2,5,24,7,2,5,24⟩,⟨1,0,0,3,4,0,true,58,0,0,0,0,0,2,0,2,1,0,0,0,0,7,1,6,24,7,2,5,23,7,2,5,24⟩,⟨1,0,0,3,8,0,true,54,6,0,0,0,0,2,0,2,12,2,0,2,12,0,0,0,0,7,1,6,24,7,2,5,24⟩,⟨1,0,0,3,16,0,true,46,6,0,0,0,0,2,0,2,12,2,0,2,12,7,1,6,24,0,0,0,0,7,2,5,24⟩,⟨1,0,0,3,32,0,true,30,6,0,0,0,0,2,0,2,12,2,0,2,12,7,1,6,24,7,2,5,24,0,0,0,0⟩,⟨2,0,0,2,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,20,5,1,4,10,5,1,4,18⟩,⟨2,0,0,2,10,0,false,52,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,5,1,4,24,5,1,4,24⟩,⟨2,0,0,2,18,0,false,44,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,24,0,0,0,0,5,1,4,24⟩,⟨2,0,0,2,34,0,false,28,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,24,5,1,4,24,0,0,0,0⟩,⟨2,0,0,2,12,0,false,50,0,0,0,0,0,1,0,1,2,0,0,0,0,0,0,0,0,5,1,4,22,5,1,4,24⟩,⟨2,0,0,2,20,0,false,42,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,22,0,0,0,0,5,1,4,24⟩,⟨2,0,0,2,36,0,false,26,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,0,2,24,0,false,38,6,0,0,0,0,1,0,1,7,1,0,1,17,0,0,0,0,0,0,0,0,5,1,4,24⟩,⟨2,0,0,2,40,0,false,22,6,0,0,0,0,1,0,1,7,1,0,1,17,0,0,0,0,5,1,4,24,0,0,0,0⟩,⟨2,0,0,2,48,0,false,14,6,0,0,0,0,1,0,1,7,1,0,1,17,5,1,4,24,0,0,0,0,0,0,0,0⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,0,5,1,4,16,5,1,4,18,5,1,4,14⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,16,5,1,4,12,5,1,4,18⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,2,1,0,1,0,0,0,0,0,5,1,4,23,5,1,4,23⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,23,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,1,3,2,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,1,5,1,4,24,5,2,3,24,5,2,3,24⟩,⟨2,0,1,3,4,0,false,58,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,23,5,2,3,23,5,2,3,24⟩,⟨2,0,1,3,16,0,false,46,6,0,0,0,0,1,0,1,7,1,0,1,17,5,1,4,24,0,0,0,0,5,2,3,24⟩,⟨2,0,1,3,32,0,false,30,6,0,0,0,0,1,0,1,7,1,0,1,17,5,1,4,24,5,2,3,24,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,2,1,0,1,0,5,1,4,24,5,2,3,23,5,2,3,23⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,9,3,0,3,7,3,0,3,9⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,14,0,0,0,0,3,0,3,10⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,14,3,0,3,10,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,14,0,0,0,0,3,0,3,10⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,14,3,0,3,10,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,9,3,0,3,7,3,0,3,9⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,9,3,0,3,7,3,0,3,9⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,15,0,0,0,0,3,0,3,9⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,14,3,0,3,10,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,0,1,0,1,0,6,1,5,24,6,2,4,24,6,2,4,24⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,9,4,0,4,7,4,0,4,9⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,9,4,0,4,7,4,0,4,9⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,15,4,0,4,9⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,13,0,0,0,0,4,0,4,11⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,11,4,0,4,13,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,22,4,1,3,13,4,1,3,14⟩]
private def p115_m3_t:ℕ→ℕ→ℕ→Bool→ℕ | 2,0,0,false=>0 | 4,0,0,false=>1 | 8,0,0,false=>2 | 16,0,0,false=>3 | 32,0,0,false=>4 | 1,0,0,false=>5 | 2,0,0,true=>6 | 4,0,0,true=>7 | 8,0,0,true=>8 | 16,0,0,true=>9 | 32,0,0,true=>10 | 6,0,0,false=>11 | 10,0,0,false=>12 | 18,0,0,false=>13 | 34,0,0,false=>14 | 12,0,0,false=>15 | 20,0,0,false=>16 | 36,0,0,false=>17 | 24,0,0,false=>18 | 40,0,0,false=>19 | 48,0,0,false=>20 | 3,0,0,false=>21 | 5,0,0,false=>22 | 9,0,0,false=>23 | 17,0,0,false=>24 | 33,0,0,false=>25 | 2,1,0,false=>26 | 4,1,0,false=>27 | 16,1,0,false=>28 | 32,1,0,false=>29 | 1,1,0,false=>30 | 6,1,0,false=>31 | 18,1,0,false=>32 | 34,1,0,false=>33 | 20,1,0,false=>34 | 36,1,0,false=>35 | 48,1,0,false=>36 | 3,1,0,false=>37 | 5,1,0,false=>38 | 17,1,0,false=>39 | 33,1,0,false=>40 | 1,0,1,false=>41 | 1,0,2,false=>41 | 3,0,1,false=>42 | 3,0,2,false=>42 | 5,0,1,false=>43 | 5,0,2,false=>43 | 9,0,1,false=>44 | 9,0,2,false=>44 | 17,0,1,false=>45 | 17,0,2,false=>45 | 33,0,1,false=>46 | 33,0,2,false=>46 | 1,1,1,false=>47 | 1,1,2,false=>47 | _,_,_,_=>0
private def p115_m3_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S87 | 13=>S5 | _=>[]
private def p115_m3_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,5,2=>S88 | 2,5,2=>S89 | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S90 | 3,5,5=>S91 | 3,5,6=>S91 | 3,6,2=>S8 | 3,6,3=>S8 | 3,6,4=>S91 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S92 | 4,5,5=>S93 | 4,5,6=>S93 | 4,6,2=>S11 | 4,6,3=>S11 | 4,6,4=>S93 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S94 | 5,5,5=>S95 | 5,5,6=>S96 | 5,6,2=>S14 | 5,6,3=>S14 | 5,6,4=>S95 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m3_c:ℕ→ℕ→FastCap | 1,1=>Fu 6 S97 | 1,2=>Fu 1 S98 | 2,1=>Fu 1 S99 | 2,2=>Fu 1 S100 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S101 | 3,4=>Fb (fun | 5,7=>(46,76,S102) | 5,8=>(1260,2625,S103) | 6,5=>(2,2,S104) | 6,6=>(6,9,S105) | 6,7=>(24,5,S106) | 7,5=>(1260,0,S107) | 7,6=>(4,7,S108) | 8,5=>(6,0,S109) | _,_=>(0,0,[])) | 3,5=>Fu 6 S110 | 3,6=>Fu 6 S111 | 3,7=>Fu 17 S112 | 3,8=>Fu 17 S113 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 6 S114 | 4,4=>Fb (fun | 5,7=>(60,136,S115) | 5,8=>(125,222,S116) | 6,5=>(66,63,S117) | 6,6=>(61,98,S118) | 6,7=>(60,76,S119) | 7,5=>(148,125,S120) | 7,6=>(13,17,S121) | 8,5=>(1,0,S122) | _,_=>(0,0,[])) | 4,5=>Fb (fun | 5,7=>(38,0,S123) | 5,8=>(38,0,S124) | 6,6=>(25,37,S125) | 6,7=>(68,76,S126) | 7,6=>(26,31,S127) | _,_=>(0,0,[])) | 4,6=>Fu 24 S128 | 4,7=>Fu 1 S25 | 4,8=>Fu 1 S25 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 6 S129 | 5,4=>Fb (fun | 5,7=>(4,8,S130) | 5,8=>(48,135,S131) | 6,5=>(420,450,S132) | 6,6=>(6,10,S133) | 6,7=>(1,1,S134) | 7,5=>(37,32,S135) | 7,6=>(26,37,S136) | 8,5=>(1,0,S137) | _,_=>(0,0,[])) | 5,5=>Fb (fun | 5,7=>(420,0,S138) | 5,8=>(24,28,S139) | 6,6=>(60,84,S140) | 6,7=>(11,15,S141) | 7,6=>(26,37,S142) | _,_=>(0,0,[])) | 5,6=>Fu 1 S143 | 5,7=>Fu 1 S25 | 5,8=>Fu 1 S25 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m3_sig:checkSP7SigTableFast p115_m3_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 2 p115_sz7) p115_m3_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m3_fl:checkFlowTable 6 p115_m3_r.length 24 (fun i=>(p115_m3_r.getD i sp7Dflt).nd) (fun i c=>(p115_m3_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m3_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m3_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m3_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m3_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m3_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m3_cap:checkAllCapFast p115_m3_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m3_h p115_m3_i p115_m3_c=true:=by rfl
private def p115_m4_r:List K7TRow:=[⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,210,2,0,2,210,7,1,6,420,7,2,5,420,7,3,4,420⟩,⟨2,0,0,2,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,420,5,1,4,215,5,1,4,205⟩,⟨2,0,0,2,10,0,false,52,0,0,0,0,0,0,0,0,0,1,0,1,193,0,0,0,0,5,1,4,324,5,1,4,324⟩,⟨2,0,0,2,18,0,false,44,0,0,0,0,0,0,0,0,0,1,0,1,210,5,1,4,306,0,0,0,0,5,1,4,324⟩,⟨2,0,0,2,34,0,false,28,0,0,0,0,0,0,0,0,0,1,0,1,210,5,1,4,306,5,1,4,324,0,0,0,0⟩,⟨2,0,0,2,12,0,false,50,0,0,0,0,0,1,0,1,193,0,0,0,0,0,0,0,0,5,1,4,324,5,1,4,324⟩,⟨2,0,0,2,20,0,false,42,0,0,0,0,0,1,0,1,210,0,0,0,0,5,1,4,306,0,0,0,0,5,1,4,324⟩,⟨2,0,0,2,36,0,false,26,0,0,0,0,0,1,0,1,210,0,0,0,0,5,1,4,306,5,1,4,324,0,0,0,0⟩,⟨2,0,0,2,24,0,false,38,6,0,0,0,0,1,0,1,210,1,0,1,210,0,0,0,0,0,0,0,0,5,1,4,420⟩,⟨2,0,0,2,40,0,false,22,6,0,0,0,0,1,0,1,210,1,0,1,210,0,0,0,0,5,1,4,420,0,0,0,0⟩,⟨2,0,0,2,48,0,false,14,6,0,0,0,0,1,0,1,210,1,0,1,210,5,1,4,420,0,0,0,0,0,0,0,0⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,77,5,1,4,276,5,1,4,240,5,1,4,248⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,77,0,0,0,0,5,1,4,276,5,1,4,240,5,1,4,248⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,69,1,0,1,57,0,0,0,0,5,1,4,349,5,1,4,366⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,69,1,0,1,67,5,1,4,338,0,0,0,0,5,1,4,366⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,77,1,0,1,77,5,1,4,338,5,1,4,349,0,0,0,0⟩,⟨2,0,1,3,2,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,210,5,1,4,403,5,2,3,324,5,2,3,324⟩,⟨2,0,1,3,4,0,false,58,0,0,0,0,0,1,0,1,210,0,0,0,0,5,1,4,403,5,2,3,324,5,2,3,324⟩,⟨2,0,1,3,16,0,false,46,6,0,0,0,0,1,0,1,210,1,0,1,210,5,1,4,420,0,0,0,0,5,2,3,420⟩,⟨2,0,1,3,32,0,false,30,6,0,0,0,0,1,0,1,210,1,0,1,210,5,1,4,420,5,2,3,420,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,77,1,0,1,77,5,1,4,392,5,2,3,349,5,2,3,366⟩,⟨2,0,1,2,2,0,true,60,0,0,0,0,0,0,0,0,0,1,0,1,44,5,1,4,358,5,1,4,224,5,1,4,214⟩,⟨2,0,1,2,4,0,true,58,0,0,0,0,0,1,0,1,44,0,0,0,0,5,1,4,358,5,1,4,224,5,1,4,214⟩,⟨2,0,1,2,16,0,true,46,6,0,0,0,0,1,0,1,44,1,0,1,44,5,1,4,420,0,0,0,0,5,1,4,333⟩,⟨2,0,1,2,32,0,true,30,6,0,0,0,0,1,0,1,44,1,0,1,44,5,1,4,420,5,1,4,333,0,0,0,0⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,128,3,0,3,160,3,0,3,132⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,0,0,0,0,3,0,3,251⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,3,0,3,251,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,0,0,0,0,3,0,3,251⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,3,0,3,251,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,420,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,65,3,0,3,168,3,0,3,187⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,65,3,0,3,168,3,0,3,187⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,0,0,0,0,3,0,3,251⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,169,3,0,3,251,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,81,1,0,1,81,6,1,5,420,6,2,4,338,6,2,4,340⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,20,4,0,4,208,4,0,4,193⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,20,4,0,4,208,4,0,4,193⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,186,4,0,4,234⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,133,0,0,0,0,4,0,4,287⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,133,4,0,4,287,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,230,4,1,3,309,4,1,3,301⟩]
private def p115_m4_t:ℕ→ℕ→ℕ→Bool→ℕ | 1,0,0,false=>0 | 6,0,0,false=>1 | 10,0,0,false=>2 | 18,0,0,false=>3 | 34,0,0,false=>4 | 12,0,0,false=>5 | 20,0,0,false=>6 | 36,0,0,false=>7 | 24,0,0,false=>8 | 40,0,0,false=>9 | 48,0,0,false=>10 | 3,0,0,false=>11 | 5,0,0,false=>12 | 9,0,0,false=>13 | 17,0,0,false=>14 | 33,0,0,false=>15 | 2,1,0,false=>16 | 4,1,0,false=>17 | 16,1,0,false=>18 | 32,1,0,false=>19 | 1,1,0,false=>20 | 2,1,0,true=>21 | 4,1,0,true=>22 | 16,1,0,true=>23 | 32,1,0,true=>24 | 6,1,0,false=>25 | 18,1,0,false=>26 | 34,1,0,false=>27 | 20,1,0,false=>28 | 36,1,0,false=>29 | 48,1,0,false=>30 | 3,1,0,false=>31 | 5,1,0,false=>32 | 17,1,0,false=>33 | 33,1,0,false=>34 | 1,0,1,false=>35 | 1,0,2,false=>35 | 3,0,1,false=>36 | 3,0,2,false=>36 | 5,0,1,false=>37 | 5,0,2,false=>37 | 9,0,1,false=>38 | 9,0,2,false=>38 | 17,0,1,false=>39 | 17,0,2,false=>39 | 33,0,1,false=>40 | 33,0,2,false=>40 | 1,1,1,false=>41 | 1,1,2,false=>41 | _,_,_,_=>0
private def p115_m4_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S87 | 13=>S5 | _=>[]
private def p115_m4_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 1,5,2=>S144 | 2,5,2=>S145 | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S90 | 3,5,5=>S91 | 3,5,6=>S91 | 3,6,2=>S8 | 3,6,3=>S8 | 3,6,4=>S91 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S146 | 4,5,5=>S147 | 4,5,6=>S148 | 4,6,2=>S11 | 4,6,3=>S11 | 4,6,4=>S148 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S94 | 5,5,5=>S95 | 5,5,6=>S95 | 5,6,2=>S14 | 5,6,3=>S14 | 5,6,4=>S95 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m4_c:ℕ→ℕ→FastCap | 1,1=>Fb (fun | 5,3=>(6,0,S149) | 5,4=>(420,3645,S150) | 6,2=>(1,0,S151) | 6,3=>(1,0,S152) | 6,4=>(2,5,S153) | 7,2=>(1,0,S151) | 7,3=>(1,0,S152) | 7,4=>(22,83,S154) | 8,2=>(1,0,S155) | 8,3=>(1,0,S152) | 8,4=>(12,75,S156) | 9,2=>(1,0,S155) | 9,3=>(1,0,S152) | 9,4=>(1,0,S157) | 10,2=>(1,0,S155) | 10,3=>(1,0,S158) | 11,2=>(1,0,S159) | _,_=>(0,0,[])) | 1,2=>Fu 1 S160 | 2,1=>Fb (fun | 5,3=>(6,0,S161) | 5,4=>(420,3645,S150) | 6,2=>(1,0,S155) | 6,3=>(1,0,S152) | 6,4=>(2,5,S162) | 7,2=>(1,0,S155) | 7,3=>(1,0,S152) | 7,4=>(22,83,S163) | 8,2=>(1,0,S155) | 8,3=>(1,0,S152) | 8,4=>(12,75,S164) | 9,2=>(1,0,S155) | 9,3=>(1,0,S152) | 9,4=>(1,0,S165) | 10,2=>(1,0,S155) | 10,3=>(1,0,S158) | 11,2=>(1,0,S159) | _,_=>(0,0,[])) | 2,2=>Fu 1 S166 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 1 S167 | 3,4=>Fb (fun | 5,7=>(138,361,S168) | 5,8=>(166,361,S169) | 6,5=>(6,19,S170) | 6,6=>(60,361,S171) | 6,7=>(88,361,S172) | 7,5=>(1,0,S173) | 7,6=>(1,0,S174) | 8,5=>(1,0,S175) | _,_=>(0,0,[])) | 3,5=>Fb (fun | 5,7=>(33,0,S176) | 5,8=>(135,2744,S177) | 6,6=>(1260,42385,S178) | 6,7=>(92,3076,S179) | 7,6=>(6,285,S180) | _,_=>(0,0,[])) | 3,6=>Fu 1260 S181 | 3,7=>Fu 1 S182 | 3,8=>Fu 1 S183 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 6 S184 | 4,4=>Fb (fun | 5,7=>(420,0,S185) | 5,8=>(60,1284,S186) | 6,5=>(33,6,S187) | 6,6=>(4,29,S188) | 6,7=>(6,81,S189) | 7,5=>(60,24,S190) | 7,6=>(6,36,S191) | 8,5=>(6,0,S192) | _,_=>(0,0,[])) | 4,5=>Fu 1 S193 | 4,6=>Fu 1 S194 | 4,7=>Fu 1 S195 | 4,8=>Fu 1 S196 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1260 S197 | 5,4=>Fb (fun | 5,7=>(420,0,S198) | 5,8=>(1260,21840,S199) | 6,5=>(29,108,S200) | 6,6=>(102,960,S201) | 6,7=>(17,158,S202) | 7,5=>(17,108,S203) | 7,6=>(6,56,S204) | 8,5=>(1,0,S205) | _,_=>(0,0,[])) | 5,5=>Fu 1 S206 | 5,6=>Fu 6 S207 | 5,7=>Fu 1 S195 | 5,8=>Fu 1 S196 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m4_sig:checkSP7SigTableFast p115_m4_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 4 p115_sz7) p115_m4_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m4_fl:checkFlowTable 6 p115_m4_r.length 420 (fun i=>(p115_m4_r.getD i sp7Dflt).nd) (fun i c=>(p115_m4_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m4_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m4_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m4_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m4_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m4_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m4_cap:checkAllCapFast p115_m4_r 85 13 2 420 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m4_h p115_m4_i p115_m4_c=true:=by rfl
private def p115_m5_r:List K7TRow:=[⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,9,2,0,2,15,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨2,0,0,2,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,16,5,1,4,17,5,1,4,15⟩,⟨2,0,0,2,10,0,false,52,0,0,0,0,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,23,5,1,4,23⟩,⟨2,0,0,2,18,0,false,44,0,0,0,0,0,0,0,0,0,1,0,1,2,5,1,4,23,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,34,0,false,28,0,0,0,0,0,0,0,0,0,1,0,1,2,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,0,2,12,0,false,50,0,0,0,0,0,1,0,1,2,0,0,0,0,0,0,0,0,5,1,4,23,5,1,4,23⟩,⟨2,0,0,2,20,0,false,42,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,23,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,36,0,false,26,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,0,2,24,0,false,38,6,0,0,0,0,1,0,1,12,1,0,1,12,0,0,0,0,0,0,0,0,5,1,4,24⟩,⟨2,0,0,2,40,0,false,22,6,0,0,0,0,1,0,1,12,1,0,1,12,0,0,0,0,5,1,4,24,0,0,0,0⟩,⟨2,0,0,2,48,0,false,14,6,0,0,0,0,1,0,1,12,1,0,1,12,5,1,4,24,0,0,0,0,0,0,0,0⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,2,5,1,4,16,5,1,4,15,5,1,4,15⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,2,0,0,0,0,5,1,4,16,5,1,4,15,5,1,4,15⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,3,1,0,1,3,0,0,0,0,5,1,4,21,5,1,4,21⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,2,1,0,1,2,5,1,4,23,0,0,0,0,5,1,4,21⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,2,1,0,1,2,5,1,4,23,5,1,4,21,0,0,0,0⟩,⟨2,0,0,1,6,0,true,56,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,7,5,0,5,9,5,0,5,8⟩,⟨2,0,0,1,10,0,true,52,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,5,0,5,9,5,0,5,14⟩,⟨2,0,0,1,18,0,true,44,0,0,0,0,0,0,0,0,0,1,0,1,1,5,0,5,12,0,0,0,0,5,0,5,11⟩,⟨2,0,0,1,34,0,true,28,0,0,0,0,0,0,0,0,0,1,0,1,1,5,0,5,12,5,0,5,12,0,0,0,0⟩,⟨2,0,0,1,12,0,true,50,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0,5,0,5,15,5,0,5,8⟩,⟨2,0,0,1,20,0,true,42,0,0,0,0,0,1,0,1,1,0,0,0,0,5,0,5,9,0,0,0,0,5,0,5,14⟩,⟨2,0,0,1,36,0,true,26,0,0,0,0,0,1,0,1,1,0,0,0,0,5,0,5,12,5,0,5,11,0,0,0,0⟩,⟨2,0,0,1,24,0,true,38,0,0,0,0,0,1,0,1,1,1,0,1,2,0,0,0,0,0,0,0,0,5,0,5,21⟩,⟨2,0,0,1,40,0,true,22,0,0,0,0,0,1,0,1,1,1,0,1,2,0,0,0,0,5,0,5,21,0,0,0,0⟩,⟨2,0,0,1,48,0,true,14,0,0,0,0,0,1,0,1,1,1,0,1,2,5,0,5,21,0,0,0,0,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,3,1,0,1,3,5,1,4,24,5,2,3,21,5,2,3,21⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,3,1,0,1,3,6,1,5,24,6,2,4,21,6,2,4,21⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,11,4,0,4,13⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,0,0,0,0,4,0,4,12⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,16,4,1,3,16,4,1,3,16⟩]
private def p115_m5_t:ℕ→ℕ→ℕ→Bool→ℕ | 1,0,0,false=>0 | 6,0,0,false=>1 | 10,0,0,false=>2 | 18,0,0,false=>3 | 34,0,0,false=>4 | 12,0,0,false=>5 | 20,0,0,false=>6 | 36,0,0,false=>7 | 24,0,0,false=>8 | 40,0,0,false=>9 | 48,0,0,false=>10 | 3,0,0,false=>11 | 5,0,0,false=>12 | 9,0,0,false=>13 | 17,0,0,false=>14 | 33,0,0,false=>15 | 6,0,0,true=>16 | 10,0,0,true=>17 | 18,0,0,true=>18 | 34,0,0,true=>19 | 12,0,0,true=>20 | 20,0,0,true=>21 | 36,0,0,true=>22 | 24,0,0,true=>23 | 40,0,0,true=>24 | 48,0,0,true=>25 | 1,1,0,false=>26 | 6,1,0,false=>27 | 18,1,0,false=>28 | 34,1,0,false=>29 | 20,1,0,false=>30 | 36,1,0,false=>31 | 48,1,0,false=>32 | 3,1,0,false=>33 | 5,1,0,false=>34 | 17,1,0,false=>35 | 33,1,0,false=>36 | 1,0,1,false=>37 | 1,0,2,false=>37 | 3,0,1,false=>38 | 3,0,2,false=>38 | 5,0,1,false=>39 | 5,0,2,false=>39 | 9,0,1,false=>40 | 9,0,2,false=>40 | 17,0,1,false=>41 | 17,0,2,false=>41 | 33,0,1,false=>42 | 33,0,2,false=>42 | 1,1,1,false=>43 | 1,1,2,false=>43 | _,_,_,_=>0
private def p115_m5_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S2 | 13=>S5 | _=>[]
private def p115_m5_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S208 | 3,5,5=>S208 | 3,6,2=>S8 | 3,6,3=>S8 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S209 | 4,5,5=>S209 | 4,6,2=>S11 | 4,6,3=>S11 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S73 | 5,5,5=>S73 | 5,6,2=>S14 | 5,6,3=>S14 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m5_c:ℕ→ℕ→FastCap | 1,1=>Fu 1 S210 | 1,2=>Fu 1 S211 | 2,1=>Fu 1 S212 | 2,2=>Fu 1 S211 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S213 | 3,4=>Fu 6 S214 | 3,5=>Fb (fun | 5,6=>(12,0,S215) | 5,7=>(33,0,S216) | 5,8=>(199,122,S217) | 6,6=>(60,52,S218) | 6,7=>(60,48,S219) | 7,6=>(1,0,S220) | _,_=>(0,0,[])) | 3,6=>Fu 12 S221 | 3,7=>Fu 60 S222 | 3,8=>Fu 2 S223 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 60 S224 | 4,4=>Fb (fun | 5,6=>(51,0,S225) | 5,7=>(420,0,S226) | 5,8=>(171,321,S227) | 6,5=>(66,39,S228) | 6,6=>(16,19,S229) | 6,7=>(13,14,S230) | 7,5=>(4,3,S231) | 7,6=>(12,15,S232) | 8,5=>(1,0,S233) | _,_=>(0,0,[])) | 4,5=>Fu 4 S234 | 4,6=>Fu 6 S235 | 4,7=>Fu 2 S236 | 4,8=>Fu 2 S236 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 60 S224 | 5,4=>Fb (fun | 5,6=>(51,0,S225) | 5,7=>(11,13,S237) | 5,8=>(171,321,S238) | 6,5=>(58,35,S239) | 6,6=>(4,5,S240) | 6,7=>(39,36,S241) | 7,5=>(4,3,S231) | 7,6=>(12,15,S242) | 8,5=>(4,0,S243) | _,_=>(0,0,[])) | 5,5=>Fu 12 S244 | 5,6=>Fu 24 S245 | 5,7=>Fu 2 S236 | 5,8=>Fu 2 S236 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m5_sig:checkSP7SigTableFast p115_m5_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 5 p115_sz7) p115_m5_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m5_fl:checkFlowTable 6 p115_m5_r.length 24 (fun i=>(p115_m5_r.getD i sp7Dflt).nd) (fun i c=>(p115_m5_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m5_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m5_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m5_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m5_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m5_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m5_cap:checkAllCapFast p115_m5_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m5_h p115_m5_i p115_m5_c=true:=by rfl
private def p115_m6_r:List K7TRow:=[⟨1,0,0,4,1,0,false,62,6,0,0,0,0,2,0,2,4,2,0,2,20,7,1,6,24,7,2,5,24,7,3,4,24⟩,⟨1,0,0,3,1,0,true,62,6,0,0,0,0,2,0,2,21,2,0,2,2,7,1,6,24,7,2,5,13,7,2,5,12⟩,⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,1,5,1,4,16,5,1,4,11,5,1,4,21⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,0,0,0,0,0,5,1,4,12,5,1,4,16,5,1,4,20⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,0,1,0,1,1,0,0,0,0,5,1,4,24,5,1,4,23⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,0,1,0,1,1,5,1,4,24,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,0,1,0,1,1,5,1,4,23,5,1,4,24,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,0,1,0,1,1,5,1,4,24,5,2,3,24,5,2,3,23⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,8,3,0,3,9⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,8,3,0,3,9⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,7,3,0,3,8,3,0,3,9⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,0,1,0,1,1,6,1,5,24,6,2,4,24,6,2,4,23⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,8,4,0,4,9⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,8,4,0,4,9⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,0,0,0,0,4,0,4,12⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,18,4,1,3,14,4,1,3,17⟩]
private def p115_m6_t:ℕ→ℕ→ℕ→Bool→ℕ | 1,0,0,false=>0 | 1,0,0,true=>1 | 3,0,0,false=>2 | 5,0,0,false=>3 | 9,0,0,false=>4 | 17,0,0,false=>5 | 33,0,0,false=>6 | 1,1,0,false=>7 | 6,1,0,false=>8 | 18,1,0,false=>9 | 34,1,0,false=>10 | 20,1,0,false=>11 | 36,1,0,false=>12 | 48,1,0,false=>13 | 3,1,0,false=>14 | 5,1,0,false=>15 | 17,1,0,false=>16 | 33,1,0,false=>17 | 1,0,1,false=>18 | 1,0,2,false=>18 | 3,0,1,false=>19 | 3,0,2,false=>19 | 5,0,1,false=>20 | 5,0,2,false=>20 | 9,0,1,false=>21 | 9,0,2,false=>21 | 17,0,1,false=>22 | 17,0,2,false=>22 | 33,0,1,false=>23 | 33,0,2,false=>23 | 1,1,1,false=>24 | 1,1,2,false=>24 | _,_,_,_=>0
private def p115_m6_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S246 | 13=>S5 | _=>[]
private def p115_m6_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,11,2=>S247 | 1,5,2=>S248 | 2,5,2=>S249 | 3,5,2=>S69 | 3,5,3=>S250 | 3,5,4=>S251 | 3,5,5=>S252 | 3,5,6=>S253 | 3,6,2=>S8 | 3,6,3=>S8 | 3,6,4=>S253 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S92 | 4,5,5=>S93 | 4,5,6=>S93 | 4,6,2=>S11 | 4,6,3=>S11 | 4,6,4=>S93 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S254 | 5,5,5=>S96 | 5,5,6=>S96 | 5,6,2=>S14 | 5,6,3=>S14 | 5,6,4=>S96 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m6_c:ℕ→ℕ→FastCap | 1,1=>Fu 1 [] | 1,2=>Fu 24 S255 | 2,1=>Fu 2 S256 | 2,2=>Fu 4 S257 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S258 | 3,4=>Fu 6 S259 | 3,5=>Fu 2 S260 | 3,6=>Fu 60 S261 | 3,7=>Fu 60 S262 | 3,8=>Fu 2 S223 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S263 | 4,4=>Fu 4 S264 | 4,5=>Fu 60 S265 | 4,6=>Fu 6 S266 | 4,7=>Fu 1 S25 | 4,8=>Fu 1 S25 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S267 | 5,4=>Fb (fun | 5,7=>(60,69,S268) | 5,8=>(47,126,S269) | 6,5=>(66,13,S270) | 6,6=>(61,53,S271) | 6,7=>(60,114,S272) | 7,5=>(66,13,S273) | 7,6=>(4,0,S274) | 8,5=>(4,0,S275) | _,_=>(0,0,[])) | 5,5=>Fu 4 S276 | 5,6=>Fu 6 S277 | 5,7=>Fu 1 S25 | 5,8=>Fu 1 S25 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m6_sig:checkSP7SigTableFast p115_m6_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 6 p115_sz7) p115_m6_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m6_fl:checkFlowTable 6 p115_m6_r.length 24 (fun i=>(p115_m6_r.getD i sp7Dflt).nd) (fun i c=>(p115_m6_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m6_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m6_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m6_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m6_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m6_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m6_cap:checkAllCapFast p115_m6_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m6_h p115_m6_i p115_m6_c=true:=by rfl
private def p115_m7_r:List K7TRow:=[⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,1,5,1,4,10,5,1,4,19,5,1,4,18⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,1,0,0,0,0,5,1,4,15,5,1,4,16,5,1,4,16⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,2,1,0,1,2,0,0,0,0,5,1,4,22,5,1,4,22⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,2,1,0,1,2,5,1,4,22,0,0,0,0,5,1,4,22⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,2,1,0,1,2,5,1,4,22,5,1,4,22,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,2,1,0,1,2,5,1,4,24,5,2,3,22,5,2,3,22⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨1,1,0,3,1,1,false,62,6,0,0,0,0,1,0,1,1,1,0,1,1,6,1,5,24,6,2,4,22,6,2,4,24⟩,⟨1,1,0,2,1,1,true,62,6,0,0,0,0,1,0,1,2,1,0,1,2,6,1,5,10,6,1,5,13,6,1,5,21⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,4,0,4,12⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,12,0,0,0,0,4,0,4,12⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,14,4,0,4,10,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,19,4,1,3,16,4,1,3,13⟩]
private def p115_m7_t:ℕ→ℕ→ℕ→Bool→ℕ | 3,0,0,false=>0 | 5,0,0,false=>1 | 9,0,0,false=>2 | 17,0,0,false=>3 | 33,0,0,false=>4 | 1,1,0,false=>5 | 6,1,0,false=>6 | 18,1,0,false=>7 | 34,1,0,false=>8 | 20,1,0,false=>9 | 36,1,0,false=>10 | 48,1,0,false=>11 | 3,1,0,false=>12 | 5,1,0,false=>13 | 17,1,0,false=>14 | 33,1,0,false=>15 | 1,0,1,false=>16 | 1,0,2,false=>16 | 1,0,1,true=>17 | 1,0,2,true=>17 | 3,0,1,false=>18 | 3,0,2,false=>18 | 5,0,1,false=>19 | 5,0,2,false=>19 | 9,0,1,false=>20 | 9,0,2,false=>20 | 17,0,1,false=>21 | 17,0,2,false=>21 | 33,0,1,false=>22 | 33,0,2,false=>22 | 1,1,1,false=>23 | 1,1,2,false=>23 | _,_,_,_=>0
private def p115_m7_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S246 | 13=>S5 | _=>[]
private def p115_m7_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,11,2=>S247 | 1,5,2=>S248 | 2,5,2=>S278 | 3,5,2=>S69 | 3,5,3=>S250 | 3,5,4=>S279 | 3,5,5=>S252 | 3,5,6=>S252 | 3,6,2=>S8 | 3,6,3=>S8 | 3,6,4=>S252 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S146 | 4,5,5=>S147 | 4,5,6=>S280 | 4,6,2=>S11 | 4,6,3=>S11 | 4,6,4=>S147 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S254 | 5,5,5=>S96 | 5,5,6=>S96 | 5,6,2=>S14 | 5,6,3=>S14 | 5,6,4=>S96 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m7_c:ℕ→ℕ→FastCap | 1,1=>Fu 1 S256 | 1,2=>Fu 1 S256 | 2,1=>Fu 1 S256 | 2,2=>Fu 1 S256 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S281 | 3,4=>Fu 6 S282 | 3,5=>Fu 60 S283 | 3,6=>Fu 60 S284 | 3,7=>Fu 1 S285 | 3,8=>Fu 2 S286 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S287 | 4,4=>Fb (fun | 5,7=>(24,33,S288) | 5,8=>(125,236,S289) | 6,5=>(66,15,S290) | 6,6=>(61,37,S291) | 6,7=>(32,18,S292) | 7,5=>(32,9,S293) | 7,6=>(1,0,S294) | 8,5=>(1,0,S295) | _,_=>(0,0,[])) | 4,5=>Fu 4 S296 | 4,6=>Fu 1260 S297 | 4,7=>Fu 1 S25 | 4,8=>Fu 1 S25 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S287 | 5,4=>Fb (fun | 5,7=>(60,112,S298) | 5,8=>(192,420,S299) | 6,5=>(29,13,S300) | 6,6=>(61,34,S301) | 6,7=>(16,10,S302) | 7,5=>(420,180,S303) | 7,6=>(1,0,S304) | 8,5=>(1,0,S305) | _,_=>(0,0,[])) | 5,5=>Fb (fun | 5,7=>(420,0,S306) | 5,8=>(31,40,S307) | 6,6=>(6,2,S308) | 6,7=>(104,36,S309) | 7,6=>(1,0,S310) | _,_=>(0,0,[])) | 5,6=>Fu 1260 S311 | 5,7=>Fu 2 S312 | 5,8=>Fu 2 S312 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m7_sig:checkSP7SigTableFast p115_m7_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 7 p115_sz7) p115_m7_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m7_fl:checkFlowTable 6 p115_m7_r.length 24 (fun i=>(p115_m7_r.getD i sp7Dflt).nd) (fun i c=>(p115_m7_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m7_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m7_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m7_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m7_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m7_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m7_cap:checkAllCapFast p115_m7_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m7_h p115_m7_i p115_m7_c=true:=by rfl
private def p115_m8_r:List K7TRow:=[⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,2,5,1,4,15,5,1,4,17,5,1,4,14⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,0,0,0,0,0,5,1,4,14,5,1,4,17,5,1,4,17⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,0,1,0,1,2,0,0,0,0,5,1,4,23,5,1,4,23⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,0,1,0,1,2,5,1,4,23,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,0,1,0,1,2,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,1,3,1,0,false,62,6,0,0,0,0,1,0,1,0,1,0,1,2,5,1,4,24,5,2,3,23,5,2,3,23⟩,⟨2,0,1,2,1,0,true,62,6,0,0,0,0,1,0,1,22,1,0,1,2,5,1,4,4,5,1,4,10,5,1,4,10⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,0,0,0,0,3,0,3,13⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,11,3,0,3,13,0,0,0,0⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,8,4,0,4,8,4,0,4,8⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,14,4,0,4,10⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,15,0,0,0,0,4,0,4,9⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,10,4,0,4,14,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,17,4,1,3,16,4,1,3,15⟩]
private def p115_m8_t:ℕ→ℕ→ℕ→Bool→ℕ | 3,0,0,false=>0 | 5,0,0,false=>1 | 9,0,0,false=>2 | 17,0,0,false=>3 | 33,0,0,false=>4 | 1,1,0,false=>5 | 1,1,0,true=>6 | 6,1,0,false=>7 | 18,1,0,false=>8 | 34,1,0,false=>9 | 20,1,0,false=>10 | 36,1,0,false=>11 | 48,1,0,false=>12 | 3,1,0,false=>13 | 5,1,0,false=>14 | 17,1,0,false=>15 | 33,1,0,false=>16 | 3,0,1,false=>17 | 3,0,2,false=>17 | 5,0,1,false=>18 | 5,0,2,false=>18 | 9,0,1,false=>19 | 9,0,2,false=>19 | 17,0,1,false=>20 | 17,0,2,false=>20 | 33,0,1,false=>21 | 33,0,2,false=>21 | 1,1,1,false=>22 | 1,1,2,false=>22 | _,_,_,_=>0
private def p115_m8_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S87 | 13=>S5 | _=>[]
private def p115_m8_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,11,2=>S247 | 1,5,2=>S313 | 2,5,2=>S314 | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S315 | 3,5,5=>S316 | 3,5,6=>S316 | 3,6,2=>S8 | 3,6,3=>S8 | 3,6,4=>S316 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S317 | 4,5,5=>S280 | 4,5,6=>S280 | 4,6,2=>S11 | 4,6,3=>S11 | 4,6,4=>S318 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S315 | 5,5,5=>S319 | 5,5,6=>S319 | 5,6,2=>S14 | 5,6,3=>S14 | 5,6,4=>S320 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m8_c:ℕ→ℕ→FastCap | 1,1=>Fu 1260 S321 | 1,2=>Fu 1260 S322 | 2,1=>Fu 1 S256 | 2,2=>Fu 1 S256 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S258 | 3,4=>Fu 6 S323 | 3,5=>Fu 6 S324 | 3,6=>Fu 2 S325 | 3,7=>Fu 6 S326 | 3,8=>Fu 6 S327 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 1 S267 | 4,4=>Fu 60 S328 | 4,5=>Fu 6 S329 | 4,6=>Fu 6 S330 | 4,7=>Fu 2 S236 | 4,8=>Fu 2 S236 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S267 | 5,4=>Fu 60 S331 | 5,5=>Fu 6 S332 | 5,6=>Fu 6 S333 | 5,7=>Fu 1 S334 | 5,8=>Fu 1 S334 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m8_sig:checkSP7SigTableFast p115_m8_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 8 p115_sz7) p115_m8_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m8_fl:checkFlowTable 6 p115_m8_r.length 24 (fun i=>(p115_m8_r.getD i sp7Dflt).nd) (fun i c=>(p115_m8_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m8_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m8_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m8_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m8_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m8_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m8_cap:checkAllCapFast p115_m8_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m8_h p115_m8_i p115_m8_c=true:=by rfl
private def p115_m9_r:List K7TRow:=[⟨2,0,0,2,3,0,false,60,0,0,0,0,0,0,0,0,0,1,0,1,1,5,1,4,15,5,1,4,20,5,1,4,12⟩,⟨2,0,0,2,5,0,false,58,0,0,0,0,0,1,0,1,1,0,0,0,0,5,1,4,15,5,1,4,20,5,1,4,12⟩,⟨2,0,0,2,9,0,false,54,6,0,0,0,0,1,0,1,1,1,0,1,1,0,0,0,0,5,1,4,23,5,1,4,23⟩,⟨2,0,0,2,17,0,false,46,6,0,0,0,0,1,0,1,1,1,0,1,1,5,1,4,23,0,0,0,0,5,1,4,23⟩,⟨2,0,0,2,33,0,false,30,6,0,0,0,0,1,0,1,1,1,0,1,1,5,1,4,23,5,1,4,23,0,0,0,0⟩,⟨2,0,0,1,3,0,true,60,0,0,0,0,0,0,0,0,0,1,0,1,1,5,0,5,8,5,0,5,8,5,0,5,7⟩,⟨2,0,0,1,5,0,true,58,0,0,0,0,0,1,0,1,1,0,0,0,0,5,0,5,8,5,0,5,8,5,0,5,7⟩,⟨2,0,0,1,9,0,true,54,0,0,0,0,0,1,0,1,1,1,0,1,1,0,0,0,0,5,0,5,11,5,0,5,11⟩,⟨2,0,0,1,17,0,true,46,0,0,0,0,0,1,0,1,1,1,0,1,1,5,0,5,11,0,0,0,0,5,0,5,11⟩,⟨2,0,0,1,33,0,true,30,0,0,0,0,0,1,0,1,1,1,0,1,1,5,0,5,11,5,0,5,11,0,0,0,0⟩,⟨3,0,1,1,6,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,18,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,34,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨3,0,1,1,20,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,36,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨3,0,1,1,48,0,false,8,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,24,0,0,0,0,0,0,0,0⟩,⟨3,0,1,1,3,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,5,0,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,8,3,0,3,8,3,0,3,8⟩,⟨3,0,1,1,17,0,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,0,0,0,0,3,0,3,11⟩,⟨3,0,1,1,33,0,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,13,3,0,3,11,0,0,0,0⟩,⟨2,1,0,1,3,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,8,4,0,4,9⟩,⟨2,1,0,1,5,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,7,4,0,4,8,4,0,4,9⟩,⟨2,1,0,1,9,1,false,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,11,4,0,4,13⟩,⟨2,1,0,1,17,1,false,40,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,11,0,0,0,0,4,0,4,13⟩,⟨2,1,0,1,33,1,false,24,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,13,4,0,4,11,0,0,0,0⟩,⟨2,1,1,2,1,1,false,56,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,4,23,4,1,3,12,4,1,3,13⟩]
private def p115_m9_t:ℕ→ℕ→ℕ→Bool→ℕ | 3,0,0,false=>0 | 5,0,0,false=>1 | 9,0,0,false=>2 | 17,0,0,false=>3 | 33,0,0,false=>4 | 3,0,0,true=>5 | 5,0,0,true=>6 | 9,0,0,true=>7 | 17,0,0,true=>8 | 33,0,0,true=>9 | 6,1,0,false=>10 | 18,1,0,false=>11 | 34,1,0,false=>12 | 20,1,0,false=>13 | 36,1,0,false=>14 | 48,1,0,false=>15 | 3,1,0,false=>16 | 5,1,0,false=>17 | 17,1,0,false=>18 | 33,1,0,false=>19 | 3,0,1,false=>20 | 3,0,2,false=>20 | 5,0,1,false=>21 | 5,0,2,false=>21 | 9,0,1,false=>22 | 9,0,2,false=>22 | 17,0,1,false=>23 | 17,0,2,false=>23 | 33,0,1,false=>24 | 33,0,2,false=>24 | 1,1,1,false=>25 | 1,1,2,false=>25 | _,_,_,_=>0
private def p115_m9_h:ℕ→List (ℕ×ℕ) | 0=>S0 | 1=>S0 | 2=>S1 | 3=>S2 | 4=>S2 | 13=>S5 | _=>[]
private def p115_m9_i:ℕ→ℕ→ℕ→List (ℕ×ℕ) | 0,11,2=>S247 | 3,5,2=>S69 | 3,5,3=>S8 | 3,5,4=>S335 | 3,5,5=>S335 | 3,6,2=>S8 | 3,6,3=>S8 | 3,7,2=>S8 | 4,5,2=>S11 | 4,5,3=>S11 | 4,5,4=>S336 | 4,5,5=>S336 | 4,6,2=>S11 | 4,6,3=>S11 | 4,7,2=>S11 | 5,5,2=>S14 | 5,5,3=>S14 | 5,5,4=>S336 | 5,5,5=>S336 | 5,6,2=>S14 | 5,6,3=>S14 | 5,7,2=>S14 | _,_,_=>[]
private def p115_m9_c:ℕ→ℕ→FastCap | 1,1=>Fu 2 S337 | 1,2=>Fu 2 S337 | 2,1=>Fu 2 S337 | 2,2=>Fu 2 S337 | 3,1=>Fu 1 [] | 3,2=>Fu 1 [] | 3,3=>Fu 4 S338 | 3,4=>Fu 24 S339 | 3,5=>Fu 33 S340 | 3,6=>Fu 33 S341 | 3,7=>Fu 6 S342 | 3,8=>Fu 420 S343 | 4,1=>Fu 1 [] | 4,2=>Fu 1 [] | 4,3=>Fu 2 S344 | 4,4=>Fu 6 S345 | 4,5=>Fu 6 S346 | 4,6=>Fu 1 S347 | 4,7=>Fu 1 S347 | 4,8=>Fu 1 S347 | 5,1=>Fu 1 [] | 5,2=>Fu 1 [] | 5,3=>Fu 1 S348 | 5,4=>Fu 6 S349 | 5,5=>Fu 6 S350 | 5,6=>Fu 6 S351 | 5,7=>Fu 2 S352 | 5,8=>Fu 2 S352 | _,_=>Fu 0 []
set_option maxHeartbeats 2000000 in
private lemma p115_m9_sig:checkSP7SigTableFast p115_m9_r p115_sz6 p115_ws6 p115_n46 p115_ord p115_ws7 3 0 0 0 5 (sp7ValidStd 3 0 0 9 p115_sz7) p115_m9_t=true:=by rfl
set_option maxHeartbeats 2000000 in
private lemma p115_m9_fl:checkFlowTable 6 p115_m9_r.length 24 (fun i=>(p115_m9_r.getD i sp7Dflt).nd) (fun i c=>(p115_m9_r.getD i sp7Dflt).cAllow c) (fun i c=>(p115_m9_r.getD i sp7Dflt).cPairG c) (fun i c=>(p115_m9_r.getD i sp7Dflt).cAvf c) (fun i c=>(p115_m9_r.getD i sp7Dflt).cPrev c) (fun i c=>(p115_m9_r.getD i sp7Dflt).cSc c) (fun i c=>(p115_m9_r.getD i sp7Dflt).cX c)=true:=by rfl
set_option maxHeartbeats 4000000 in
private lemma p115_m9_cap:checkAllCapFast p115_m9_r 85 13 2 24 p115_ws7 (s7AN 3 0 0 true) (s7BN 13 3 0 0 0 p115_sz7 p115_ws7 true) p115_m9_h p115_m9_i p115_m9_c=true:=by rfl

set_option maxHeartbeats 1200000 in
private lemma close_p115_sp7 (L : Finset B13) {L3 : Finset B13}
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
    (hsurj : ∀ c : Fin 6, ∃ B : ↑L3, c3 B = c)
    (hwsq : ∀ f : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) → (∀ c : Fin 6, ∃ B : ↑L3, f B = c) → ∑ c : Fin 6, cWt6 f c ^ 2 ≤ ∑ c : Fin 6, cWt6 c3 c ^ 2)
    (hcb1c : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c6 0) (hcb2c : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c6 0)
    (hsc0 : cSz6 c3 (c6 0) = 3) (hsc1 : cSz6 c3 (c6 1) = 3) (hsc2 : cSz6 c3 (c6 2) = 3)
    (hsc3 : cSz6 c3 (c6 3) = 2) (hsc4 : cSz6 c3 (c6 4) = 1) (hsc5 : cSz6 c3 (c6 5) = 1) : False := by
  have hsz6 : ∀ i : Fin 6, cSz6 c3 (c6 i) = p115_sz6 i.1 := fun i => by fin_cases i <;> assumption
  obtain ⟨hsurj1, hL3c, hwc, hn4_raw, hb₁c, hb₂c⟩ := sp7_profile_setup hL3_def b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hsurj 0 0 hcb1c hcb2c p115_sz6 hsz6
  have hws6 : ∀ i : Fin 6, cWt6 c3 (c6 i) = p115_ws6 i.1 := fun i => by rw [hwc i]; fin_cases i <;> decide
  have hn46 : ∀ i : Fin 6, (Finset.univ.filter fun B : ↑L3 => c3 B = c6 i ∧ B.1.card = 4).card = p115_n46 i.1 := fun i => by rw [hn4_raw i]; fin_cases i <;> decide
  have hpos : ∀ B ∈ L3, 1 ≤ B.card := fun B hB => by have := ((mL3i hL3_def).mp hB).2; omega
  obtain ⟨hhit1, hhit2, hhit3⟩ := k6_hits_of_wsq_max hpos c3 hc3 hsurj1 hwsq
  have hord_inj : Function.Injective p115_ordF := by intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
  have hord_eq : ∀ c : Fin 6, p115_ord c.1 = (p115_ordF c).1 := fun c => by fin_cases c <;> rfl
  have hhas3 : ∃ B : ↑L3, c3 B = c6 (p115_ordF ⟨3, by decide⟩) ∧ B.1.card = 3 := by
    have hsp_pos : 0 < cSz6 c3 (c6 (p115_ordF ⟨3, by decide⟩)) := by rw [hsz6]; decide
    obtain ⟨B, hB⟩ := card_pos.mp hsp_pos
    have hBc : c3 B = c6 (p115_ordF ⟨3, by decide⟩) := (mem_filter.mp hB).2
    have hBne1 : B.1 ≠ b₁ := fun h => by
      have : c6 (p115_ordF ⟨3, by decide⟩) = c6 0 := hBc.symm.trans ((congrArg c3 (Subtype.ext h)).trans (hcb1c hb₁c.1))
      have := hc6_inj this; revert this; decide
    have hBne2 : B.1 ≠ b₂ := fun h => by
      have : c6 (p115_ordF ⟨3, by decide⟩) = c6 0 := hBc.symm.trans ((congrArg c3 (Subtype.ext h)).trans (hcb2c hb₂c.1))
      have := hc6_inj this; revert this; decide
    have hle := hrest3 B.1 ((mL3i hL3_def).mp B.2).1 hBne1 hBne2
    have hge := ((mL3i hL3_def).mp B.2).2
    exact ⟨B, hBc, by omega⟩
  obtain ⟨c7, Bsp, hc7, hBsp_c, hBsp_3, hBsp_7, hc7_ne_Bsp, hS6_eq, hdisj_sp, hSne_eq, hsz7_ne, hsz7_sp, hws7_sp⟩ :=
    exists_split_3block_k7 hL3_def b₁ b₂ hb₁4 hb₂4 hrest3 c3 hc3 c6 hc6_inj p115_ordF hord_inj ⟨3, by decide⟩ hhas3
  have hb₁_ne_Bsp : (⟨b₁, hb₁c.1⟩ : ↑L3) ≠ Bsp := fun h => by have := congrArg (fun X : ↑L3 => X.1.card) h; dsimp at this; omega
  have hb₂_ne_Bsp : (⟨b₂, hb₂c.1⟩ : ↑L3) ≠ Bsp := fun h => by have := congrArg (fun X : ↑L3 => X.1.card) h; dsimp at this; omega
  have hb₁c7 : ∃ h1 : b₁ ∈ L3, c7 ⟨b₁, h1⟩ = ⟨0, by omega⟩ := ⟨hb₁c.1, (hc7_ne_Bsp ⟨b₁, hb₁c.1⟩ hb₁_ne_Bsp ⟨0, by decide⟩).mpr (by simpa [p115_ordF] using hb₁c.2)⟩
  have hb₂c7 : ∃ h2 : b₂ ∈ L3, c7 ⟨b₂, h2⟩ = ⟨0, by omega⟩ := ⟨hb₂c.1, (hc7_ne_Bsp ⟨b₂, hb₂c.1⟩ hb₂_ne_Bsp ⟨0, by decide⟩).mpr (by simpa [p115_ordF] using hb₂c.2)⟩
  have hsz7 : ∀ c : Fin 6, (Finset.univ.filter fun B : ↑L3 => c7 B = ⟨c.1, by omega⟩).card = p115_sz7 c.1 := fun c => by
    by_cases hc : c = ⟨3, by decide⟩
    · subst hc; have := hsz7_sp; rw [hsz6] at this; simp [p115_ordF, p115_sz6, p115_sz7] at this ⊢; omega
    · rw [hsz7_ne c hc, hsz6]; fin_cases c <;> first | exact absurd rfl hc | decide
  have hws7 : ∀ c : Fin 6, (cS c7 ⟨c.1, by omega⟩).card = p115_ws7 c.1 := fun c => by
    by_cases hc : c = ⟨3, by decide⟩
    · subst hc; have := hws7_sp; rw [sp7_colorSupp_card_eq_colWt6 c3 hc3, hws6] at this; simp [p115_ordF, p115_ws6, p115_ws7] at this ⊢; omega
    · rw [hSne_eq c hc, sp7_colorSupp_card_eq_colWt6 c3 hc3, hws6]; fin_cases c <;> first | exact absurd rfl hc | decide
  have hsz_last : (Finset.univ.filter fun B : ↑L3 => c7 B = 6).card = 1 := by
    have heq : (Finset.univ.filter fun B : ↑L3 => c7 B = 6) = {Bsp} := by
      ext B; simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
      · intro h6; by_contra hne
        have hbij := Finite.injective_iff_bijective.mp (hc6_inj.comp hord_inj)
        obtain ⟨c, hc⟩ := hbij.2 (c3 B)
        have := (hc7_ne_Bsp B hne c).mpr hc.symm; rw [h6] at this; have := congrArg Fin.val this; dsimp at this; omega
      · intro h; exact h ▸ hBsp_7
    rw [heq, card_singleton]
  have hw_last : (cS c7 6).card = 3 := by rw [hS6_eq, hBsp_3]
  let Vact : B13 := Finset.univ.filter fun v : Fin 13 => (if v ∈ cS c7 6 then 5 else 6) < (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  obtain ⟨hVact_disj, hnd_out, hbase_v⟩ := sp7_vact_base L hL3_def hsize hlin hcov b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c7 hc7 3 0 0 p115_sz7 (by decide) (by decide) (by decide) hdisj_sp hb₁c7 hb₂c7 hsz7
  have hI : (b₁ ∩ b₂).card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    by_contra hne; rw [Finset.not_disjoint_iff_nonempty_inter] at hne
    exact hc3 ⟨b₁, hb₁c.1⟩ ⟨b₂, hb₂c.1⟩ (fun h => hne12 (congrArg Subtype.val h)) hne (hb₁c.2.trans hb₂c.2.symm)
  let rk (v : Fin 13) : ℕ := sp7Rank (mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) (if v ∈ cS c7 6 then 1 else 0) (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0)
  by_cases hlt10 : ∃ v ∈ Vact, rk v < 10
  · let rks := Vact.image rk
    have hrks_ne : rks.Nonempty := by obtain ⟨v, hv, _⟩ := hlt10; exact ⟨rk v, mem_image_of_mem rk hv⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, m = rks.min' hrks_ne := ⟨_, rfl⟩
    obtain ⟨v0, hv0V, hrv0⟩ := mem_image.mp (hm_eq ▸ min'_mem rks hrks_ne)
    have hm_le : ∀ v ∈ Vact, m ≤ rk v := fun v hv => hm_eq ▸ min'_le rks (rk v) (mem_image_of_mem rk hv)
    have hm_lt10 : m < 10 := by obtain ⟨v, hv, hlt⟩ := hlt10; exact lt_of_le_of_lt (hm_le v hv) hlt
    have hvalid : ∀ v ∈ Vact, sp7ValidStd 3 0 0 m p115_sz7 (mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) (if v ∈ cS c7 6 then 1 else 0) (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0) (decide (some v0 = some v)) = true := fun v hv => by
      unfold sp7ValidStd; dsimp only; rw [Bool.and_eq_true]; refine ⟨(hbase_v v hv).2.2.2, ?_⟩
      rw [if_pos (Nat.blt_eq.mpr hm_lt10)]
      by_cases hvu : v0 = v
      · subst hvu; simp only [decide_true, ↓reduceIte, Nat.beq_eq]; exact hrv0
      · have hne : decide (some v0 = some v) = false := decide_eq_false (fun h => hvu (Option.some.inj h))
        rw [hne, if_neg (by decide : false = true → False)]
        by_cases hm0 : m = 0
        · rw [if_pos (Nat.beq_eq.mpr hm0), Nat.blt_eq]; by_contra h0; push Not at h0
          have hrk0v : rk v = 0 := by dsimp only [rk]; omega
          have hd0v0 : (L3.filter fun b => v0 ∈ b).card = 0 := by rw [(hbase_v v0 hv0V).1]; exact sp7_rk0_d3 _ (mask6Of_lt _) (if v0 ∈ cS c7 6 then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega) (hrv0.trans hm0)
          have hd0v : (L3.filter fun b => v ∈ b).card = 0 := by rw [(hbase_v v hv).1]; exact sp7_rk0_d3 _ (mask6Of_lt _) (if v ∈ cS c7 6 then 1 else 0) (by split_ifs <;> omega) (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0) (by split_ifs <;> omega) hrk0v
          have hv0_nW : v0 ∉ L3.biUnion id := fun h => by obtain ⟨b, hb, hb'⟩ := mem_biUnion.mp h; have : 0 < (L3.filter fun x => v0 ∈ x).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb'⟩⟩; omega
          have hv_nW : v ∉ L3.biUnion id := fun h => by obtain ⟨b, hb, hb'⟩ := mem_biUnion.mp h; have : 0 < (L3.filter fun x => v ∈ x).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb'⟩⟩; omega
          have hsub : L3.biUnion id ⊆ Finset.univ \ {v0, v} := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_insert.mp hm with rfl | h'; exact hv0_nW hx; exact hv_nW (mem_singleton.mp h' ▸ hx)⟩
          have hc := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hvu] at hc; omega
        · rw [if_neg (fun h => hm0 (Nat.beq_eq.mp h)), Nat.ble_eq]; exact hm_le v hv
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv0_d3 : (L3.filter fun b => v0 ∈ b).card = 0 := by
        rw [(hbase_v v0 hv0V).1]; exact sp7_rk0_d3 _ (mask6Of_lt _) (if v0 ∈ cS c7 6 then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega) hrv0
      exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 1 5 (fun _ => ⟨v0, hv0_d3, rfl⟩) (fun h => by omega) p115_m0_r 24 (sp7ValidStd 3 0 0 0 p115_sz7) p115_m0_t p115_m0_h p115_m0_i p115_m0_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m0_sig p115_m0_fl p115_m0_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m1_r 1260 (sp7ValidStd 3 0 0 1 p115_sz7) p115_m1_t p115_m1_h p115_m1_i p115_m1_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m1_sig p115_m1_fl p115_m1_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m3_r 24 (sp7ValidStd 3 0 0 2 p115_sz7) p115_m3_t p115_m3_h p115_m3_i p115_m3_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m3_sig p115_m3_fl p115_m3_cap
    · exfalso
      have hv0_ok := hvalid v0 hv0V; rw [decide_eq_true rfl] at hv0_ok
      have hnv := sp7_all64_spec (fun m6 sl b4 => !sp7ValidStd 3 0 0 3 p115_sz7 m6 sl b4 true) rfl (mask6Of fun c : Fin 6 => v0 ∈ cS c7 ⟨c.1, by omega⟩) (mask6Of_lt _) (if v0 ∈ cS c7 6 then 1 else 0) (by split_ifs <;> omega) (if v0 ∈ b₁ then 1 else if v0 ∈ b₂ then 2 else 0) (by split_ifs <;> omega)
      rw [hv0_ok] at hnv; exact absurd hnv (by decide)
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m4_r 420 (sp7ValidStd 3 0 0 4 p115_sz7) p115_m4_t p115_m4_h p115_m4_i p115_m4_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m4_sig p115_m4_fl p115_m4_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m5_r 24 (sp7ValidStd 3 0 0 5 p115_sz7) p115_m5_t p115_m5_h p115_m5_i p115_m5_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m5_sig p115_m5_fl p115_m5_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m6_r 24 (sp7ValidStd 3 0 0 6 p115_sz7) p115_m6_t p115_m6_h p115_m6_i p115_m6_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m6_sig p115_m6_fl p115_m6_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m7_r 24 (sp7ValidStd 3 0 0 7 p115_sz7) p115_m7_t p115_m7_h p115_m7_i p115_m7_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m7_sig p115_m7_fl p115_m7_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m8_r 24 (sp7ValidStd 3 0 0 8 p115_sz7) p115_m8_t p115_m8_h p115_m8_i p115_m8_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m8_sig p115_m8_fl p115_m8_cap
    · exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last (some v0) Vact hVact_disj hnd_out true 0 5 (fun h => by omega) (fun h => by omega) p115_m9_r 24 (sp7ValidStd 3 0 0 9 p115_sz7) p115_m9_t p115_m9_h p115_m9_i p115_m9_c hvalid (fun _ => sp7_filter_some_card Vact v0 hv0V) p115_m9_sig p115_m9_fl p115_m9_cap
  · push Not at hlt10
    have hvalid10 : ∀ v ∈ Vact, sp7ValidStd 3 0 0 10 p115_sz7 (mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) (if v ∈ cS c7 6 then 1 else 0) (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0) (decide (none = some v)) = true := fun v hv => by
      unfold sp7ValidStd; dsimp only; rw [Bool.and_eq_true, if_neg (by decide : Nat.blt 10 10 = true → False), Bool.and_eq_true]
      have hge10 := hlt10 v hv; dsimp only [rk] at hge10
      have hle := sp7_rk_le10 (mask6Of fun c : Fin 6 => v ∈ cS c7 ⟨c.1, by omega⟩) (mask6Of_lt _) (if v ∈ cS c7 6 then 1 else 0) (by split_ifs <;> omega) (if v ∈ b₁ then 1 else if v ∈ b₂ then 2 else 0) (by split_ifs <;> omega)
      exact ⟨(hbase_v v hv).2.2.2, rfl, Nat.beq_eq.mpr (by omega)⟩
    exact close_k6_sp7_mode L hL3_def hsize hlin hcov hMcore b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hd3 c3 hc3 c6 hc6_inj p115_sz6 p115_ws6 p115_n46 hsz6 hws6 hn46 hhit1 hhit2 hhit3 p115_ordF hord_inj p115_ord hord_eq c7 Bsp hc7 13 3 0 0 0 p115_sz7 p115_ws7 hL3c (by decide) (by decide) (by decide) hBsp_c hBsp_3 hBsp_7 hc7_ne_Bsp hS6_eq hdisj_sp (fun c hne => hSne_eq c (fun h => hne (congrArg Fin.val h))) hb₁c7 hb₂c7 hI hsz7 hws7 hsz_last hw_last none Vact hVact_disj hnd_out false 0 5 (fun h => by omega) (fun h => by omega) p115_m2_r 24 (sp7ValidStd 3 0 0 10 p115_sz7) p115_m2_t p115_m2_h p115_m2_i p115_m2_c hvalid10 (fun h => absurd h (by decide)) p115_m2_sig p115_m2_fl p115_m2_cap

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq cb1 cb2 hcb1c hcb2c sc hpred
  obtain ⟨h0, h1, h2, h3, h4, h5, e1, e2⟩ := hpred
  exact close_p115_sp7 L rfl hsize hlin hcov hMcore hW12 hd3 b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c6 hc6_inj hc3 hsurj hwsq (e1 ▸ hcb1c) (e2 ▸ hcb2c) h0 h1 h2 h3 h4 h5


end
