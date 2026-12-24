import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TCEng
open Finset
private def sumNat (n : ℕ) (f : ℕ→ ℕ) : ℕ :=
  (List.range n).foldl (fun acc j=>acc+f j) 0
private def tcMoveIdx (k clIdx c : ℕ) : ℕ :=
  if Nat.blt c clIdx then c
  else if Nat.beq c (k - 1) then clIdx
  else c+1
private def tcMatchStats (k code clIdx L3c : ℕ) (szs ws n4s : ℕ→ ℕ) : Bool :=
  Nat.beq (sumNat k fun i=>((code / 16 ^ i) % 16) / 3) L3c &&
  (List.range k).all fun c =>
    let orig:=tcMoveIdx k clIdx c
    let w:=(code / 16 ^ orig) % 16
    Nat.beq (w / 3) (szs c)&&Nat.beq w (ws c)&&Nat.beq (w % 3) (n4s c)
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
private lemma eMP : ∀ (k : ℕ) (f : Fin k→ ℕ),
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i≤ j→ f (e i)≤ f (e j)
  | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | k+1,f=>by
    obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image univ f Finset.univ_nonempty
    obtain ⟨e',he'⟩:=eMP k (fun i=>f (cmin.succAbove i))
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
      Function.Injective f∧At=univ.image f∧
      ∀ i : Fin r,i.1+1≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=eMP At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_contra hlt
  have hle : score (f i)≤ i.1:=by omega
  let sub : B13:=(univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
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
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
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
    (hrem_all : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,v≠s0 →
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card
  let Slast : B13:=univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
  let T0 : B13:=univ.filter fun v=>v∉Slast∧rem0 v=13 - k
  let Eavail : Finset B13:=(L2 \ univ.biUnion N0).filter fun e=>e⊆T0
  let IsMatch (Mset : Finset B13) : Prop :=
    Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
  have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
    ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
  have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
    rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
  have hmax : ∃ Mlast,IsMatch Mlast∧∀ M',IsMatch M'→ M'.card≤ Mlast.card:=by
    let S:=(range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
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
  have hN_bi : univ.biUnion N=univ.biUnion N0∪Mlast:=by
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
      ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ rem0 v:=fun v=>by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
  · have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1;omega
  · let Tset:=univ.filter fun v : Fin 13 =>
      k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13
    refine star_acyclic ((M.filter fun e=>e.card=2) \ univ.biUnion N)
      (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2:=(mem_sdiff.mp he).1
    have henotN:=(mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e∉univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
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
      have he'notN0 : e'∉univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
      have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=by
        intro hh;exact (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ he')
      have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N) ⊂
          ((L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0):=by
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
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ s∉A.1)
    (hSl_lt : (univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1).card < 14 - k)
    (N0 : Fin k→ Finset B13)
    (hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_s : ((L.filter fun e=>e.card=2∧s∈e) \ univ.biUnion N0).card≤ 14 - k)
    (hrem_other : ∀ v : Fin 13,v≠s →
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card
  by_cases hs13 : rem0 s≤ 13 - k
  · exact cKS1 L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by by_cases hvs : v=s;subst hvs;exact hs13;exact hrem_other v hvs)
      (fun A hAc v hv _=>hrem_Slast A hAc v hv)
  · have hs14 : rem0 s=14 - k:=by dsimp only [rem0] at hs13 ⊢;omega
    let Slast : B13:=univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
    have hs_not_Sl : s∉Slast:=fun h=>by
      obtain ⟨A,hAc,hsA⟩:=(mem_filter.mp h).2;exact hs_not A hAc hsA
    let Evs : Finset B13:=(L.filter fun e=>e.card=2∧s∈e) \ univ.biUnion N0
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
    have he0_notN0 : e0∉univ.biUnion N0:=(mem_sdiff.mp he0_Evs).2
    let T0 : B13:=univ.filter fun v=>v∉Slast∧v∉e0∧rem0 v=13 - k
    let Eavail : Finset B13:=(L2 \ univ.biUnion N0).filter fun e=>e⊆T0
    let IsMatch (Mset : Finset B13) : Prop :=
      Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
    have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
      ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
    have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
      rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
    have hmax : ∃ Mrest,IsMatch Mrest∧∀ M',IsMatch M'→ M'.card≤ Mrest.card:=by
      let S:=(range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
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
    have hN_bi : univ.biUnion N=univ.biUnion N0∪Mlast:=by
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
        ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ rem0 v:=fun v=>by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v∈e0,
        ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card < rem0 v:=by
      intro v hve0
      have hEv_in : e0∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1,(mem_filter.mp he0_L2).2,hve0⟩,he0_notN0⟩
      have hEv_not : e0∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
    · by_cases hvs : v=s
      · rw [hvs];have hlt:=hM_lt_e0 s he0_s;dsimp only [rem0] at hlt;omega
      · have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1;omega
    · let Tset:=univ.filter fun v : Fin 13 =>
        k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13
      refine star_acyclic ((M.filter fun e=>e.card=2) \ univ.biUnion N)
        (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2:=(mem_sdiff.mp he).1
      have henotN:=(mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e∉univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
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
        have he'notN0 : e'∉univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
        have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N) ⊂
            ((L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0):=by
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
    have hsub : univ.image f⊆U:=image_subset_iff.mpr fun i _=>hfU i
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
      have himg_sub : univ.image f'⊆M.biUnion id:=by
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
private lemma eSEe (At U : B13) (score : Fin 13→ ℕ)
    (hAtU : At⊆U) (hUeven : U.card % 2=0)
    (hcnt : ∀ b : ℕ,b+1 < U.card→ (At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=univ.image f∧
      ∀ i : Fin r,min (i.1+1) (U.card - 1)≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=eMP At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card≤ U.card:=card_le_card hAtU
  have hstep : ∀ i : Fin At.card,i.1+1 < U.card→ i.1+1≤ score (f i):=fun i hiU=>by
    by_contra hlt
    have hle : score (f i)≤ i.1:=by omega
    let sub : B13:=(univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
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
    (hneed : ∀ v : Fin 13,need v≤ (univ.filter fun t : Fin m=>v∈A t).card)
    (hstair : ∀ t : Fin m,∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧A t=univ.image f∧
      ∀ i : Fin r,
        (if (univ \ S (cols t)).card % 2=0
          then min (i.1+1) ((univ \ S (cols t)).card - 1)
          else i.1+1)+min
          (univ.filter fun t' : Fin m=>t'.1 < t.1∧f i∉S (cols t')).card
          (need (f i) - 1 - (univ.filter fun t' : Fin m=>t.1 < t'.1∧f i∈A t').card) ≤
          ((L.filter fun e=>e.card=2∧f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k→ Finset B13,
      (∀ c,N0 c⊆L.filter fun e=>e.card=2)∧
      (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)∧
      (∀ c,∀ e∈N0 c,Disjoint e (S c))∧
      (∀ c₁ c₂,c₁≠c₂→ Disjoint (N0 c₁) (N0 c₂))∧
      (∀ c,(∀ i,cols i≠c)→ N0 c=∅)∧
      (∀ v : Fin 13,need v ≤
        ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion N0).card):=by
  let L2:=L.filter fun e=>e.card=2
  suffices hstep : ∀ (s : ℕ) (hs : s≤ m),
      ∃ M : Fin s→ Finset B13,
        (∀ i : Fin s,M i⊆L2)∧
        (∀ i : Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ i : Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩)))∧
        (∀ i j : Fin s,i≠j→ Disjoint (M i) (M j))∧
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card ≤
          ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion M).card) by
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=hstep m le_rfl
    let N0 : Fin k→ Finset B13:=fun c =>
      if h : ∃ i : Fin m,cols i=c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m,N0 (cols i)=M i:=fun i=>by
      have hex : ∃ j : Fin m,cols j=cols i:=⟨i,rfl⟩
      simp only [N0,dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : univ.biUnion N0=univ.biUnion M:=by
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
      have h0 : (univ.filter fun t' : Fin m=>m≤ t'.1∧v∈A t').card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro t ht;have:=(mem_filter.mp ht).2.1;omega
      have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
    have hfilt : (univ.filter fun t' : Fin m=>0≤ t'.1∧v∈A t') =
        (univ.filter fun t' : Fin m=>v∈A t'):=by ext t';simp
    rw [hfilt];have:=hneed v;omega
  | succ s ih =>
    intro hsm
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
    let t : Fin m:=⟨s,hsm⟩
    let U : B13:=univ \ S (cols t)
    let usedE : Finset B13:=univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e)∩usedE).card
    let fut (v : Fin 13) : ℕ:=(univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t').card
    let Eavail : Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
    have hEavail2 : ∀ e∈Eavail,e.card=2:=fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e∈Eavail,e⊆U:=fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v≤ (univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')).card:=by
      intro v
      let Ev:=(L.filter fun e=>e.card=2∧v∈e)∩usedE
      let Tv:=univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')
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
    let Iact : Finset (Fin r):=univ.filter fun i : Fin r=>mdegPrev (f i)+fut (f i) < need (f i)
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
    have hM'bi : univ.biUnion M'=usedE∪Mnew:=by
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
      have hfut_rel : (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card =
          (if v∈A t then 1 else 0)+fut v:=by
        have hdisj_f : Disjoint (if v∈A t then ({t} : Finset (Fin m)) else ∅)
            (univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2=>?_
            rw [mem_singleton.mp h1] at h2;have:=(mem_filter.mp h2).2.1;omega
          · exact disjoint_empty_left _
        have hun : (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t') =
            (if v∈A t then ({t} : Finset (Fin m)) else ∅) ∪
            (univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          ext t';simp only [mem_filter,mem_univ,true_and,mem_union]
          by_cases ht' : t'=t
          · subst ht';split_ifs with hv <;> simp [t,hv]
          · have hne : t'.1≠s:=fun h=>ht' (Fin.ext h)
            split_ifs <;> simp [t,ht'] <;> omega
        rw [hun,card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev:=hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (univ.filter fun t' : Fin m=>s+1≤ t'.1∧v∈A t').card=fut v:=rfl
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
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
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
private def cWt6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  ∑ B∈univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSz6 {L3 : Finset B13} (f : ↑L3→ Fin 6) (c : Fin 6) : ℕ :=
  (univ.filter (fun B : ↑L3=>f B=c)).card
private lemma cScW6 {L3 : Finset B13}
    (f : ↑L3→ Fin 6) (hf : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (c : Fin 6) :
    (cS f c).card=cWt6 f c:=by
  let cls:=univ.filter fun B : ↑L3=>f B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=by
    intro B₁ h1 B₂ h2 hne
    show Disjoint B₁.1 B₂.1
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hf B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne_int)
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS f c=cls.biUnion fun B=>B.1:=by
    ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj];rfl
private lemma mL3i {L L3 : Finset B13} (h : L3=L.filter fun b=>3≤ b.card) {b : B13} :
    b∈L3↔b∈L∧3≤ b.card:=by rw [h,mem_filter]
private lemma degI13 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (v : Fin 13) :
    (L.filter fun e=>e.card=2∧v∈e).card +
    2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
    ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
  let Lv:=L.filter fun b=>v∈b
  have hpart : univ.erase v=Lv.biUnion fun b=>b.erase v:=by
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
private lemma d3_eq_color_count_k6 {L3 : Finset B13}
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6) (v : Fin 13) :
    (L3.filter fun b=>v∈b).card =
      (univ.filter fun c : Fin 5=>v∈cS c3 (c6 ⟨c.1,by omega⟩)).card +
      (if v∈cS c3 (c6 5) then 1 else 0):=by
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hcard6 : (L3.filter fun b=>v∈b).card =
      (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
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
      exact hne.ne_empty (disjoint_iff_inter_eq_empty.mp hd)
    have hun : Edisj∪Ehit=E2:=by
      ext e;simp only [Edisj,Ehit,E2,mem_union,mem_filter]
      constructor
      · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
      · rintro ⟨hL,h2,hv⟩
        by_cases hd : Disjoint e Sc
        · left;exact ⟨hL,h2,hv,hd⟩
        · right;exact ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr (fun he=>hd (disjoint_iff_inter_eq_empty.mpr he))⟩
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
set_option maxHeartbeats 1200000 in
private theorem close_k6_w12_12_m0 (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3=L.filter fun b=>3≤ b.card)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter (fun b=>3≤ b.card),a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (c3 : ↑L3→ Fin 6) (hc3 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (hsz0 : cSz6 c3 (c6 0)=4) (hw0 : cWt6 c3 (c6 0)=12)
    (hsz1 : cSz6 c3 (c6 1)=4) (hw1 : cWt6 c3 (c6 1)=12)
    (hw5 : cWt6 c3 (c6 5)=3)
    (cA cB cC : Fin 6) (hcA_ne : cA≠0∧cA≠1∧cA≠5) (hcB_ne : cB≠0∧cB≠1∧cB≠5)
    (hcC_ne : cC≠0∧cC≠1∧cC≠5) (hAB : cA≠cB) (hAC : cA≠cC) (hBC : cB≠cC)
    (hwA : cWt6 c3 (c6 cA)≤ 4) (hwB : cWt6 c3 (c6 cB)≤ 4) (hwC : cWt6 c3 (c6 cC)≤ 8)
    (hun8 : 8≤ (cS c3 (c6 cA)∪cS c3 (c6 cB)∪cS c3 (c6 cC)).card)
    (vstar : Fin 13) (hvstar0 : (L3.filter fun b=>vstar∈b).card=0) :
    False:=by
  have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
  have hv_not_supp : ∀ c : Fin 6,vstar∉cS c3 c:=fun c h=>by
    obtain ⟨B,_,hvB⟩:=mcS.mp h
    have : 0 < (L3.filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
    omega
  have hS0_card : (cS c3 (c6 0)).card=12:=(cScW6 c3 hc3 (c6 0)).trans hw0
  have hS1_card : (cS c3 (c6 1)).card=12:=(cScW6 c3 hc3 (c6 1)).trans hw1
  have hS5_card : (cS c3 (c6 5)).card=3:=(cScW6 c3 hc3 (c6 5)).trans hw5
  have hS0_eq : cS c3 (c6 0)=univ.erase vstar :=
    eq_of_subset_of_card_le (fun v hv=>mem_erase.mpr ⟨fun h=>hv_not_supp (c6 0) (h ▸ hv),mem_univ v⟩)
      (by rw [card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin,hS0_card])
  have hS1_eq : cS c3 (c6 1)=univ.erase vstar :=
    eq_of_subset_of_card_le (fun v hv=>mem_erase.mpr ⟨fun h=>hv_not_supp (c6 1) (h ▸ hv),mem_univ v⟩)
      (by rw [card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin,hS1_card])
  have hcls_all3 : ∀ c : Fin 6,cSz6 c3 c=4→ cWt6 c3 c=12→ ∀ B : ↑L3,c3 B=c→ B.1.card=3:=by
    intro c hsz hwt B hBc
    have hge3 : ∀ X : ↑L3,3≤ X.1.card:=fun X=>((mL3i hL3_def).mp X.2).2
    have hBmem : B∈univ.filter (fun X : ↑L3=>c3 X=c):=mem_filter.mpr ⟨mem_univ _,hBc⟩
    have hsum:=add_sum_erase (univ.filter fun X : ↑L3=>c3 X=c) (fun X : ↑L3=>X.1.card) hBmem
    have hrest_ge : 3*((univ.filter fun X : ↑L3=>c3 X=c).erase B).card ≤
        ∑ X∈(univ.filter fun X : ↑L3=>c3 X=c).erase B,X.1.card:=by
      calc 3*_=∑ _X∈(univ.filter fun X : ↑L3=>c3 X=c).erase B,3:=by rw [sum_const,smul_eq_mul,mul_comm]
        _≤ _:=sum_le_sum fun X _=>hge3 X
    have hcard_er : ((univ.filter fun X : ↑L3=>c3 X=c).erase B).card=3:=by
      rw [card_erase_of_mem hBmem];unfold cSz6 at hsz;omega
    have hB3:=hge3 B;unfold cWt6 at hwt;omega
  let cls0:=univ.filter fun B : ↑L3=>c3 B=c6 0
  have hcls0_card : cls0.card=4:=hsz0
  obtain ⟨cls0a,h0a_sub,h0a_card⟩:=exists_subset_card_eq (show 2≤ cls0.card by omega)
  let cls0b:=cls0 \ cls0a
  have h0b_card : cls0b.card=2:=by rw [card_sdiff,inter_eq_left.mpr h0a_sub,hcls0_card,h0a_card]
  have h6_cov : ∀ x : Fin 6,x=0∨x=1∨x=5∨x=cA∨x=cB∨x=cC:=by
    intro x
    let S : Finset (Fin 6):={0,1,5,cA,cB,cC}
    have hSc : S.card=6:=by
      dsimp only [S]
      rw [card_insert_of_notMem (by simp [hcA_ne.1.symm,hcB_ne.1.symm,hcC_ne.1.symm]),
          card_insert_of_notMem (by simp [hcA_ne.2.1.symm,hcB_ne.2.1.symm,hcC_ne.2.1.symm]),
          card_insert_of_notMem (by simp [hcA_ne.2.2.symm,hcB_ne.2.2.symm,hcC_ne.2.2.symm]),
          card_insert_of_notMem (by simp [hAB,hAC]),
          card_pair hBC]
    have hSuniv : S=univ:=eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,hSc])
    have hxS : x∈S:=hSuniv ▸ mem_univ x
    simp only [S,mem_insert,mem_singleton] at hxS;exact hxS
  let c7 : ↑L3→ Fin 7:=fun B =>
    if c3 B=c6 cA then 0
    else if c3 B=c6 cB then 1
    else if c3 B=c6 cC then 2
    else if c3 B=c6 0 then (if B∈cls0a then 3 else 4)
    else if c3 B=c6 1 then 5
    else 6
  have hc7_inj : ∀ A B : ↑L3,c7 A=c7 B→ c3 A=c3 B:=by
    intro A B heq
    have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
    have hcases : ∀ X : ↑L3,
        (c7 X=0→ c3 X=c6 cA)∧
        (c7 X=1→ c3 X=c6 cB)∧
        (c7 X=2→ c3 X=c6 cC)∧
        (c7 X=3→ c3 X=c6 0)∧
        (c7 X=4→ c3 X=c6 0)∧
        (c7 X=5→ c3 X=c6 1)∧
        (c7 X=6→ c3 X=c6 5):=by
      intro X;dsimp only [c7]
      by_cases hA : c3 X=c6 cA;· rw [if_pos hA];refine ⟨fun _=>hA,?_,?_,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
      rw [if_neg hA]
      by_cases hB : c3 X=c6 cB;· rw [if_pos hB];refine ⟨?_,fun _=>hB,?_,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
      rw [if_neg hB]
      by_cases hC : c3 X=c6 cC;· rw [if_pos hC];refine ⟨?_,?_,fun _=>hC,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
      rw [if_neg hC]
      by_cases h0 : c3 X=c6 0
      · rw [if_pos h0];by_cases ha : X∈cls0a
        · rw [if_pos ha];refine ⟨?_,?_,?_,fun _=>h0,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
        · rw [if_neg ha];refine ⟨?_,?_,?_,?_,fun _=>h0,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
      rw [if_neg h0]
      by_cases h1 : c3 X=c6 1;· rw [if_pos h1];refine ⟨?_,?_,?_,?_,?_,fun _=>h1,?_⟩ <;> (intro h;exact absurd h (by decide))
      rw [if_neg h1]
      refine ⟨?_,?_,?_,?_,?_,?_,fun _=>?_⟩
      all_goals try (intro h;exact absurd h (by decide))
      obtain ⟨i,hi⟩:=hc6_bij.2 (c3 X)
      have hneA : i≠cA:=fun h=>hA (hi.symm.trans (congrArg c6 h))
      have hneB : i≠cB:=fun h=>hB (hi.symm.trans (congrArg c6 h))
      have hneC : i≠cC:=fun h=>hC (hi.symm.trans (congrArg c6 h))
      have hne0 : i≠0:=fun h=>h0 (hi.symm.trans (congrArg c6 h))
      have hne1 : i≠1:=fun h=>h1 (hi.symm.trans (congrArg c6 h))
      have hi5 : i=5:=by
        have hmem:=h6_cov i;simp [hneA,hneB,hneC,hne0,hne1] at hmem;exact hmem
      exact hi.symm.trans (congrArg c6 hi5)
    have hA:=hcases A;have hB:=hcases B
    have hv : (c7 A).1 < 7:=(c7 A).2
    have h7 : c7 A=0∨c7 A=1∨c7 A=2∨c7 A=3∨c7 A=4∨c7 A=5∨c7 A=6:=by
      rcases c7 A with ⟨v,hv⟩;interval_cases v <;> simp
    rcases h7 with h | h | h | h | h | h | h
    · exact (hA.1 h).trans (hB.1 (heq.symm.trans h)).symm
    · exact (hA.2.1 h).trans (hB.2.1 (heq.symm.trans h)).symm
    · exact (hA.2.2.1 h).trans (hB.2.2.1 (heq.symm.trans h)).symm
    · exact (hA.2.2.2.1 h).trans (hB.2.2.2.1 (heq.symm.trans h)).symm
    · exact (hA.2.2.2.2.1 h).trans (hB.2.2.2.2.1 (heq.symm.trans h)).symm
    · exact (hA.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.1 (heq.symm.trans h)).symm
    · exact (hA.2.2.2.2.2.2 h).trans (hB.2.2.2.2.2.2 (heq.symm.trans h)).symm
  have hc7 : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B:=fun A B hAB' hint heq =>
    hc3 A B hAB' hint (hc7_inj A B heq)
  have hS7_0 : cS c7 0=cS c3 (c6 cA):=by
    ext v;simp only [mcS,c7];constructor
    · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA
      · exact ⟨B,hA,hv⟩
      all_goals exact absurd hB (by decide)
    · rintro ⟨B,hB,hv⟩;exact ⟨B,by rw [if_pos hB],hv⟩
  have hS7_1 : cS c7 1=cS c3 (c6 cB):=by
    ext v;simp only [mcS,c7];constructor
    · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB'
      · exact absurd hB (by decide)
      · exact ⟨B,hB',hv⟩
      all_goals exact absurd hB (by decide)
    · rintro ⟨B,hB,hv⟩
      have hneA : c3 B≠c6 cA:=fun h=>hAB (hc6_inj (h.symm.trans hB))
      exact ⟨B,by rw [if_neg hneA,if_pos hB],hv⟩
  have hS7_2 : cS c7 2=cS c3 (c6 cC):=by
    ext v;simp only [mcS,c7];constructor
    · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC
      · exact absurd hB (by decide)
      · exact absurd hB (by decide)
      · exact ⟨B,hC,hv⟩
      all_goals exact absurd hB (by decide)
    · rintro ⟨B,hB,hv⟩
      have hneA : c3 B≠c6 cA:=fun h=>hAC (hc6_inj (h.symm.trans hB))
      have hneB : c3 B≠c6 cB:=fun h=>hBC (hc6_inj (h.symm.trans hB))
      exact ⟨B,by rw [if_neg hneA,if_neg hneB,if_pos hB],hv⟩
  have hS7_3_card : (cS c7 3).card=6:=by
    have heq : cS c7 3=cls0a.biUnion fun B=>B.1:=by
      ext v;simp only [mcS,mem_biUnion,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a
        · exact absurd hB (by decide)
        · exact absurd hB (by decide)
        · exact absurd hB (by decide)
        · exact ⟨B,h0a,hv⟩
        all_goals exact absurd hB (by decide)
      · rintro ⟨B,h0a,hv⟩
        have h0 : c3 B=c6 0:=(mem_filter.mp (h0a_sub h0a)).2
        have hnA : c3 B≠c6 cA:=fun h=>hcA_ne.1 (hc6_inj (h.symm.trans h0))
        have hnB : c3 B≠c6 cB:=fun h=>hcB_ne.1 (hc6_inj (h.symm.trans h0))
        have hnC : c3 B≠c6 cC:=fun h=>hcC_ne.1 (hc6_inj (h.symm.trans h0))
        exact ⟨B,by rw [if_neg hnA,if_neg hnB,if_neg hnC,if_pos h0,if_pos h0a],hv⟩
    have hdisj : (cls0a : Set (↑L3)).PairwiseDisjoint fun B=>B.1:=fun A hA B hB hne=>by
      show Disjoint A.1 B.1;rw [disjoint_iff_inter_eq_empty];by_contra hne'
      exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne')
        ((mem_filter.mp (h0a_sub hA)).2.trans (mem_filter.mp (h0a_sub hB)).2.symm)
    rw [heq,card_biUnion hdisj,sum_congr rfl fun B hB=>hcls_all3 (c6 0) hsz0 hw0 B (mem_filter.mp (h0a_sub hB)).2,
        sum_const,smul_eq_mul,h0a_card]
  have hS7_4_card : (cS c7 4).card=6:=by
    have heq : cS c7 4=cls0b.biUnion fun B=>B.1:=by
      ext v;simp only [mcS,mem_biUnion,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a
        · exact absurd hB (by decide)
        · exact absurd hB (by decide)
        · exact absurd hB (by decide)
        · exact absurd hB (by decide)
        · exact ⟨B,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h0⟩,h0a⟩,hv⟩
        all_goals exact absurd hB (by decide)
      · rintro ⟨B,h0b,hv⟩
        have h0 : c3 B=c6 0:=(mem_filter.mp (mem_sdiff.mp h0b).1).2
        have hn0a : B∉cls0a:=(mem_sdiff.mp h0b).2
        have hnA : c3 B≠c6 cA:=fun h=>hcA_ne.1 (hc6_inj (h.symm.trans h0))
        have hnB : c3 B≠c6 cB:=fun h=>hcB_ne.1 (hc6_inj (h.symm.trans h0))
        have hnC : c3 B≠c6 cC:=fun h=>hcC_ne.1 (hc6_inj (h.symm.trans h0))
        exact ⟨B,by rw [if_neg hnA,if_neg hnB,if_neg hnC,if_pos h0,if_neg hn0a],hv⟩
    have hdisj : (cls0b : Set (↑L3)).PairwiseDisjoint fun B=>B.1:=fun A hA B hB hne=>by
      show Disjoint A.1 B.1;rw [disjoint_iff_inter_eq_empty];by_contra hne'
      exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne')
        ((mem_filter.mp (mem_sdiff.mp hA).1).2.trans (mem_filter.mp (mem_sdiff.mp hB).1).2.symm)
    rw [heq,card_biUnion hdisj,sum_congr rfl fun B hB=>hcls_all3 (c6 0) hsz0 hw0 B (mem_filter.mp (mem_sdiff.mp hB).1).2,
        sum_const,smul_eq_mul,h0b_card]
  have hS7_6 : cS c7 6=cS c3 (c6 5):=by
    ext v;simp only [mcS,c7];constructor
    · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a h1
      all_goals try exact absurd hB (by decide)
      obtain ⟨x,hx⟩:=hc6_bij.2 (c3 B)
      rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hx.symm h0
      · exact absurd hx.symm h1
      · exact ⟨B,hx.symm,hv⟩
      · exact absurd hx.symm hA
      · exact absurd hx.symm hB'
      · exact absurd hx.symm hC
    · rintro ⟨B,hB,hv⟩
      have hnA : c3 B≠c6 cA:=fun h=>hcA_ne.2.2 (hc6_inj (h.symm.trans hB))
      have hnB : c3 B≠c6 cB:=fun h=>hcB_ne.2.2 (hc6_inj (h.symm.trans hB))
      have hnC : c3 B≠c6 cC:=fun h=>hcC_ne.2.2 (hc6_inj (h.symm.trans hB))
      have hn0 : c3 B≠c6 0:=fun h=>absurd (hc6_inj (h.symm.trans hB)) (by decide)
      have hn1 : c3 B≠c6 1:=fun h=>absurd (hc6_inj (h.symm.trans hB)) (by decide)
      exact ⟨B,by rw [if_neg hnA,if_neg hnB,if_neg hnC,if_neg hn0,if_neg hn1],hv⟩
  have havf_ab : ∀ (ci : Fin 6),ci≠0→ ci≠1→ cWt6 c3 (c6 ci)≤ 4 →
      ∀ v : Fin 13,v≠vstar→ v∉cS c3 (c6 ci) →
        (L.filter fun e=>e.card=2∧v∈e).card ≤
          3+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (c6 ci))).card:=by
    intro ci hci0 hci1 hwci v hvne hvnc
    have hwc_eq : (cS c3 (c6 ci)).card=cWt6 c3 (c6 ci):=cScW6 c3 hc3 (c6 ci)
    by_cases hle3 : cWt6 c3 (c6 ci)≤ 3
    · have h0:=wsq_avail_k6 L hL3_def hlin c3 c6 hc6_inj (fun i=>if hi : i < 6 then cWt6 c3 (c6 ⟨i,hi⟩) else 0)
        (fun i=>by simp [i.2,cScW6 c3 hc3]) v ⟨0,by decide⟩
      let Sc:=cS c3 (c6 ci)
      let Ehit:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>(e∩Sc).Nonempty
      have hpart : (L.filter fun e=>e.card=2∧v∈e).card =
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc).card+Ehit.card:=by
        have hd : Disjoint (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc) Ehit :=
          disjoint_left.mpr fun e h1 h2=>(mem_filter.mp h2).2.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2.2.2)
        have hu : (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc)∪Ehit=L.filter fun e=>e.card=2∧v∈e:=by
          ext e;simp only [Ehit,mem_union,mem_filter];constructor
          · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
          · rintro ⟨hL,h2,hv⟩;by_cases hdj : Disjoint e Sc
            · left;exact ⟨hL,h2,hv,hdj⟩
            · right;exact ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr (fun he=>hdj (disjoint_iff_inter_eq_empty.mpr he))⟩
        rw [← hu,card_union_of_disjoint hd]
      have hEhit_le : Ehit.card≤ Sc.card:=by
        have hinj : (Ehit.attach.image fun e=>((mem_filter.mp e.2).2).choose).card=Ehit.card:=by
          rw [show Ehit.card=Ehit.attach.card from card_attach.symm]
          refine card_image_of_injective _ fun e1 e2 heq=>Subtype.ext ?_
          have hu1:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).1
          have hu1S:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).2
          have hu2:=heq ▸ (mem_inter.mp ((mem_filter.mp e2.2).2).choose_spec).1
          have hne_vu : v≠((mem_filter.mp e1.2).2).choose:=fun h=>hvnc (h ▸ hu1S)
          by_contra hne
          have h2 : ({v,((mem_filter.mp e1.2).2).choose} : Finset (Fin 13))⊆e1.1∩e2.1:=by
            intro x hx;rcases mem_insert.mp hx with rfl | hx'
            · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e1.2).1).2.2,(mem_filter.mp (mem_filter.mp e2.2).1).2.2⟩
            · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1,hu2⟩
          have hc:=(card_le_card h2).trans (hlin e1.1 (mem_filter.mp (mem_filter.mp e1.2).1).1 e2.1 (mem_filter.mp (mem_filter.mp e2.2).1).1 hne)
          rw [card_pair hne_vu] at hc;omega
        rw [← hinj];exact card_le_card fun u hu=>by
          obtain ⟨e,_,rfl⟩:=mem_image.mp hu;exact (mem_inter.mp ((mem_filter.mp e.2).2).choose_spec).2
      dsimp only [Sc] at hpart hEhit_le;omega
    ·
      have hw4 : cWt6 c3 (c6 ci)=4:=by omega
      have hsz1_ci : cSz6 c3 (c6 ci)=1:=by
        have h3 : 3*cSz6 c3 (c6 ci)≤ cWt6 c3 (c6 ci):=by
          unfold cWt6 cSz6
          calc 3*_=∑ _B∈univ.filter (fun B : ↑L3=>c3 B=c6 ci),3:=by rw [sum_const,smul_eq_mul,mul_comm]
            _≤ _:=sum_le_sum fun B _=>((mL3i hL3_def).mp B.2).2
        have hpos : 1≤ cSz6 c3 (c6 ci):=by
          by_contra h0;have : cSz6 c3 (c6 ci)=0:=by omega
          have he : univ.filter (fun B : ↑L3=>c3 B=c6 ci)=∅:=card_eq_zero.mp this
          unfold cWt6 at hw4;rw [he,sum_empty] at hw4;omega
        omega
      obtain ⟨Bci,hBci_m⟩:=card_pos.mp (by omega : 0 < cSz6 c3 (c6 ci))
      have hBci_c : c3 Bci=c6 ci:=(mem_filter.mp hBci_m).2
      have hS_eq : cS c3 (c6 ci)=Bci.1:=by
        have hcls : (univ.filter fun X : ↑L3=>c3 X=c6 ci)={Bci} :=
          (eq_of_subset_of_card_le (by intro X hX;rw [mem_singleton.mp hX];exact hBci_m) (by rw [card_singleton];exact hsz1_ci.le)).symm
        ext u;simp only [mcS];constructor
        · rintro ⟨X,hXc,huX⟩;have : X=Bci:=mem_singleton.mp (hcls ▸ mem_filter.mpr ⟨mem_univ _,hXc⟩);exact this ▸ huX
        · intro hu;exact ⟨Bci,hBci_c,hu⟩
      have hBci_4 : Bci.1.card=4:=by rw [← hS_eq,hwc_eq,hw4]
      have hall_hit_Bci : ∀ k : Fin 6,cSz6 c3 (c6 k)=4→ cS c3 (c6 k)=univ.erase vstar →
          k≠ci→ ∀ A : ↑L3,c3 A=c6 k→ (A.1∩cS c3 (c6 ci)).Nonempty:=by
        intro k hszk hSk hkne A hAk
        let clsk:=univ.filter fun X : ↑L3=>c3 X=c6 k
        have hBsub : Bci.1⊆clsk.biUnion fun X=>X.1:=by
          intro u hu
          have huS : u∈cS c3 (c6 k):=hSk ▸ mem_erase.mpr ⟨fun h=>hv_not_supp (c6 ci) (h ▸ hS_eq.symm ▸ hu),mem_univ u⟩
          obtain ⟨X,hXc,huX⟩:=mcS.mp huS
          exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,hXc⟩,huX⟩
        have hdisj : (clsk : Set (↑L3)).PairwiseDisjoint fun X=>X.1:=fun X hX Y hY hne=>by
          show Disjoint X.1 Y.1;rw [disjoint_iff_inter_eq_empty];by_contra hne'
          exact hc3 X Y hne (Finset.nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
        have hsum4 : ∑ X∈clsk,(X.1∩Bci.1).card=4:=by
          have hun : (clsk.biUnion fun X=>X.1∩Bci.1)=Bci.1:=by
            ext u;simp only [mem_biUnion,mem_inter];constructor
            · rintro ⟨_,_,_,hu⟩;exact hu
            · intro hu;obtain ⟨X,hX,huX⟩:=mem_biUnion.mp (hBsub hu);exact ⟨X,hX,huX,hu⟩
          have hdisj' : (clsk : Set (↑L3)).PairwiseDisjoint fun X=>X.1∩Bci.1:=fun X hX Y hY hne =>
            (hdisj hX hY hne).mono inter_subset_left inter_subset_left
          rw [← card_biUnion hdisj',hun,hBci_4]
        have hle1 : ∀ X∈clsk,(X.1∩Bci.1).card≤ 1:=fun X hX=>by
          have hne : X.1≠Bci.1:=fun h=>hkne (hc6_inj ((mem_filter.mp hX).2.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBci_c)))
          exact hlin X.1 ((mL3i hL3_def).mp X.2).1 Bci.1 ((mL3i hL3_def).mp Bci.2).1 hne
        have hAmem : A∈clsk:=mem_filter.mpr ⟨mem_univ _,hAk⟩
        have hsplit:=add_sum_erase clsk (fun X=>(X.1∩Bci.1).card) hAmem
        have hrest_le : ∑ X∈clsk.erase A,(X.1∩Bci.1).card≤ 3:=by
          calc _≤ ∑ _X∈clsk.erase A,1:=sum_le_sum fun X hX=>hle1 X (mem_erase.mp hX).2
            _=(clsk.erase A).card:=by rw [sum_const,smul_eq_mul,mul_one]
            _=3:=by rw [card_erase_of_mem hAmem];exact show clsk.card - 1=3 by rw [show clsk.card=4 from hszk]
        have hpos : 0 < (A.1∩Bci.1).card:=by omega
        rw [hS_eq];exact card_pos.mp hpos
      have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      obtain ⟨B0,hB0c,hvB0⟩:=mcS.mp hvS0
      obtain ⟨B1,hB1c,hvB1⟩:=mcS.mp hvS1
      obtain ⟨u0,hu0⟩:=hall_hit_Bci 0 hsz0 hS0_eq hci0.symm B0 hB0c
      obtain ⟨u1,hu1⟩:=hall_hit_Bci 1 hsz1 hS1_eq hci1.symm B1 hB1c
      have hu0_ne_u1 : u0≠u1:=by
        intro h;subst h
        have hne01 : B0.1≠B1.1:=fun heq=>by
          have : c6 0=c6 1:=hB0c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hB1c)
          exact absurd (hc6_inj this) (by decide)
        have hvu0 : v≠u0:=fun hv=>hvnc (hv ▸ (mem_inter.mp hu0).2)
        have h2 : ({v,u0} : Finset (Fin 13))⊆B0.1∩B1.1:=by
          intro x hx;rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hvB0,hvB1⟩
          · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(mem_inter.mp hu0).1,(mem_inter.mp hu1).1⟩
        have hc:=(card_le_card h2).trans (hlin B0.1 ((mL3i hL3_def).mp B0.2).1 B1.1 ((mL3i hL3_def).mp B1.2).1 hne01)
        rw [card_pair hvu0] at hc;omega
      let Sc:=cS c3 (c6 ci)
      let Ehit:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>(e∩Sc).Nonempty
      have hpart : (L.filter fun e=>e.card=2∧v∈e).card =
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc).card+Ehit.card:=by
        have hd : Disjoint (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc) Ehit :=
          disjoint_left.mpr fun e h1 h2=>(mem_filter.mp h2).2.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2.2.2)
        have hu : (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc)∪Ehit=L.filter fun e=>e.card=2∧v∈e:=by
          ext e;simp only [Ehit,mem_union,mem_filter];constructor
          · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
          · rintro ⟨hL,h2,hv⟩;by_cases hdj : Disjoint e Sc
            · left;exact ⟨hL,h2,hv,hdj⟩
            · right;exact ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr (fun he=>hdj (disjoint_iff_inter_eq_empty.mpr he))⟩
        rw [← hu,card_union_of_disjoint hd]
      have hEhit_le2 : Ehit.card≤ 2:=by
        let SE:=Ehit.attach.image fun e=>((mem_filter.mp e.2).2).choose
        have hSE_card : SE.card=Ehit.card:=by
          rw [show Ehit.card=Ehit.attach.card from card_attach.symm]
          refine card_image_of_injective _ fun e1 e2 heq=>Subtype.ext ?_
          have hu1':=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).1
          have hu1S:=(mem_inter.mp ((mem_filter.mp e1.2).2).choose_spec).2
          have hu2':=heq ▸ (mem_inter.mp ((mem_filter.mp e2.2).2).choose_spec).1
          have hne_vu : v≠((mem_filter.mp e1.2).2).choose:=fun h=>hvnc (h ▸ hu1S)
          by_contra hne
          have h2 : ({v,((mem_filter.mp e1.2).2).choose} : Finset (Fin 13))⊆e1.1∩e2.1:=by
            intro x hx;rcases mem_insert.mp hx with rfl | hx'
            · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e1.2).1).2.2,(mem_filter.mp (mem_filter.mp e2.2).1).2.2⟩
            · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hu1',hu2'⟩
          have hc:=(card_le_card h2).trans (hlin e1.1 (mem_filter.mp (mem_filter.mp e1.2).1).1 e2.1 (mem_filter.mp (mem_filter.mp e2.2).1).1 hne)
          rw [card_pair hne_vu] at hc;omega
        have hSE_sub : SE⊆Sc \ {u0,u1}:=by
          intro u hu;obtain ⟨e,_,rfl⟩:=mem_image.mp hu
          have hspec:=(mem_filter.mp e.2).2.choose_spec
          have hEL:=(mem_filter.mp (mem_filter.mp e.2).1).1
          have hE2:=(mem_filter.mp (mem_filter.mp e.2).1).2.1
          have hEv:=(mem_filter.mp (mem_filter.mp e.2).1).2.2
          refine mem_sdiff.mpr ⟨(mem_inter.mp hspec).2,?_⟩
          simp only [mem_insert,mem_singleton,not_or];constructor
          · intro heq0
            have hvu0 : v≠u0:=fun hv=>hvnc (hv ▸ (mem_inter.mp hu0).2)
            have hne_eB : e.1≠B0.1:=fun h=>by have:=((mL3i hL3_def).mp B0.2).2;rw [← h] at this;omega
            have h2 : ({v,u0} : Finset (Fin 13))⊆e.1∩B0.1:=by
              intro x hx;rcases mem_insert.mp hx with rfl | hx'
              · exact mem_inter.mpr ⟨hEv,hvB0⟩
              · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨heq0 ▸ (mem_inter.mp hspec).1,(mem_inter.mp hu0).1⟩
            have hc:=(card_le_card h2).trans (hlin e.1 hEL B0.1 ((mL3i hL3_def).mp B0.2).1 hne_eB)
            rw [card_pair hvu0] at hc;omega
          · intro heq1
            have hvu1 : v≠u1:=fun hv=>hvnc (hv ▸ (mem_inter.mp hu1).2)
            have hne_eB : e.1≠B1.1:=fun h=>by have:=((mL3i hL3_def).mp B1.2).2;rw [← h] at this;omega
            have h2 : ({v,u1} : Finset (Fin 13))⊆e.1∩B1.1:=by
              intro x hx;rcases mem_insert.mp hx with rfl | hx'
              · exact mem_inter.mpr ⟨hEv,hvB1⟩
              · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨heq1 ▸ (mem_inter.mp hspec).1,(mem_inter.mp hu1).1⟩
            have hc:=(card_le_card h2).trans (hlin e.1 hEL B1.1 ((mL3i hL3_def).mp B1.2).1 hne_eB)
            rw [card_pair hvu1] at hc;omega
        have hsub01 : ({u0,u1} : Finset (Fin 13))⊆Sc:=by
          intro x hx;rcases mem_insert.mp hx with rfl | hx'
          · exact (mem_inter.mp hu0).2
          · rw [mem_singleton.mp hx'];exact (mem_inter.mp hu1).2
        have hle:=card_le_card hSE_sub
        rw [hSE_card,card_sdiff,inter_eq_left.mpr hsub01,card_pair hu0_ne_u1,hwc_eq,hw4] at hle
        exact hle
      dsimp only [Sc] at hpart;omega
  let UABC:=cS c3 (c6 cA)∪cS c3 (c6 cB)∪cS c3 (c6 cC)
  let R:=(univ.erase vstar) \ UABC
  let R8:=R.filter fun v=>v∉cS c3 (c6 5)
  let R6:=R.filter fun v=>v∈cS c3 (c6 5)
  have hR_card : R.card≤ 4:=by
    have hUsub : UABC⊆univ.erase vstar:=fun v hv =>
      mem_erase.mpr ⟨fun h=>by
        subst h;simp only [UABC,mem_union] at hv
        rcases hv with (hA | hB) | hC
        · exact hv_not_supp (c6 cA) hA
        · exact hv_not_supp (c6 cB) hB
        · exact hv_not_supp (c6 cC) hC,mem_univ v⟩
    rw [card_sdiff,inter_eq_left.mpr hUsub,card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin]
    dsimp only [UABC];omega
  have hR8_card : R8.card≤ 4:=(card_le_card (filter_subset _ _)).trans hR_card
  have hR6_card : R6.card≤ 3:=by
    calc R6.card≤ (cS c3 (c6 5)).card:=card_le_card fun v hv=>(mem_filter.mp hv).2
      _=3:=hS5_card
  have hR8_nR6 : Disjoint R8 R6:=disjoint_left.mpr fun v h1 h2=>(mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hv_nR : vstar∉R:=fun h=>(mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have hd2_vstar : (L.filter fun e=>e.card=2∧vstar∈e).card=12:=by
    have hdeg:=degI13 L hsize hlin hcov hb4 vstar
    have hd40 : ((L.filter fun b=>b.card=4).filter fun b=>vstar∈b).card=0:=by
      have hsub : (L.filter fun b=>b.card=4).filter (fun b=>vstar∈b)⊆L3.filter fun b=>vstar∈b :=
        fun b hb=>by
          have:=mem_filter.mp hb;have:=mem_filter.mp this.1
          exact mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨this.1,by omega⟩,(mem_filter.mp hb).2⟩
      have:=card_le_card hsub;omega
    rw [← hL3_def,hvstar0,hd40] at hdeg;omega
  have hd2_R8 : ∀ v∈R8,(L.filter fun e=>e.card=2∧v∈e).card=8:=by
    intro v hv
    have hvR:=(mem_filter.mp hv).1
    have hvne : v≠vstar:=(mem_erase.mp (mem_sdiff.mp hvR).1).1
    have hvnU : v∉UABC:=(mem_sdiff.mp hvR).2
    have hvn5 : v∉cS c3 (c6 5):=(mem_filter.mp hv).2
    have hvnA : v∉cS c3 (c6 cA):=fun h=>hvnU (mem_union_left _ (mem_union_left _ h))
    have hvnB : v∉cS c3 (c6 cB):=fun h=>hvnU (mem_union_left _ (mem_union_right _ h))
    have hvnC : v∉cS c3 (c6 cC):=fun h=>hvnU (mem_union_right _ h)
    have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hd3v : (L3.filter fun b=>v∈b).card=2:=by
      have hcnt : (L3.filter fun b=>v∈b).card=(univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
        rw [d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v,card_filter,Fin.sum_univ_five,card_filter,Fin.sum_univ_six];rfl
      rw [hcnt]
      have heq : (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c))={0,1}:=by
        ext x;simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton];constructor
        · intro hx;rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx hvn5
          · exact absurd hx hvnA
          · exact absurd hx hvnB
          · exact absurd hx hvnC
        · rintro (rfl | rfl);exact hvS0;exact hvS1
      rw [heq,card_pair (by decide)]
    have hd4v : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem];intro b hb
      have hb4e : b.card=4:=(mem_filter.mp (mem_filter.mp hb).1).2
      have hb3 : b∈L3:=(mL3i hL3_def).mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by omega⟩
      have hvb : v∈b:=(mem_filter.mp hb).2
      obtain ⟨x,hx⟩:=hc6_bij.2 (c3 ⟨b,hb3⟩)
      have hvx : v∈cS c3 (c6 x):=mcS.mpr ⟨⟨b,hb3⟩,hx.symm,hvb⟩
      rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
      · have:=hcls_all3 (c6 0) hsz0 hw0 ⟨b,hb3⟩ hx.symm;dsimp only at this;omega
      · have:=hcls_all3 (c6 1) hsz1 hw1 ⟨b,hb3⟩ hx.symm;dsimp only at this;omega
      · exact hvn5 hvx
      · exact hvnA hvx
      · exact hvnB hvx
      · exact hvnC hvx
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3v,hd4v] at hdeg;omega
  have hd2_R6 : ∀ v∈R6,(L.filter fun e=>e.card=2∧v∈e).card=6:=by
    intro v hv
    have hvR:=(mem_filter.mp hv).1
    have hvne : v≠vstar:=(mem_erase.mp (mem_sdiff.mp hvR).1).1
    have hvnU : v∉UABC:=(mem_sdiff.mp hvR).2
    have hv5 : v∈cS c3 (c6 5):=(mem_filter.mp hv).2
    have hvnA : v∉cS c3 (c6 cA):=fun h=>hvnU (mem_union_left _ (mem_union_left _ h))
    have hvnB : v∉cS c3 (c6 cB):=fun h=>hvnU (mem_union_left _ (mem_union_right _ h))
    have hvnC : v∉cS c3 (c6 cC):=fun h=>hvnU (mem_union_right _ h)
    have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hd3v : (L3.filter fun b=>v∈b).card=3:=by
      have hcnt : (L3.filter fun b=>v∈b).card=(univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
        rw [d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v,card_filter,Fin.sum_univ_five,card_filter,Fin.sum_univ_six];rfl
      rw [hcnt]
      have heq : (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c))={0,1,5}:=by
        ext x;simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton];constructor
        · intro hx;rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hx hvnA
          · exact absurd hx hvnB
          · exact absurd hx hvnC
        · rintro (rfl | rfl | rfl);exact hvS0;exact hvS1;exact hv5
      rw [heq];decide
    have hd4v : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem];intro b hb
      have hb4e : b.card=4:=(mem_filter.mp (mem_filter.mp hb).1).2
      have hb3 : b∈L3:=(mL3i hL3_def).mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by omega⟩
      have hvb : v∈b:=(mem_filter.mp hb).2
      obtain ⟨x,hx⟩:=hc6_bij.2 (c3 ⟨b,hb3⟩)
      have hvx : v∈cS c3 (c6 x):=mcS.mpr ⟨⟨b,hb3⟩,hx.symm,hvb⟩
      rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
      · have:=hcls_all3 (c6 0) hsz0 hw0 ⟨b,hb3⟩ hx.symm;dsimp only at this;omega
      · have:=hcls_all3 (c6 1) hsz1 hw1 ⟨b,hb3⟩ hx.symm;dsimp only at this;omega
      · have hle3 : b.card≤ cWt6 c3 (c6 5):=by
          unfold cWt6
          exact single_le_sum (f:=fun B : ↑L3=>B.1.card) (fun _ _=>Nat.zero_le _)
            (mem_filter.mpr ⟨mem_univ (⟨b,hb3⟩ : ↑L3),hx.symm⟩)
        omega
      · exact hvnA hvx
      · exact hvnB hvx
      · exact hvnC hvx
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hd3v,hd4v] at hdeg;omega
  have hd2_other : ∀ v : Fin 13,v≠vstar→ v∉R →
      (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 5 else 6:=by
    intro v hvne hvnR
    have hvU : v∈UABC:=by by_contra h;exact hvnR (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne,mem_univ v⟩,h⟩)
    have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
    have hcnt : (L3.filter fun b=>v∈b).card=(univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
      rw [d3_eq_color_count_k6 c3 hc3 c6 hc6_inj v,card_filter,Fin.sum_univ_five,card_filter,Fin.sum_univ_six];rfl
    obtain ⟨cu,hcu_ne,hvu⟩ : ∃ cu : Fin 6,cu≠0∧cu≠1∧cu≠5∧v∈cS c3 (c6 cu):=by
      simp only [UABC,mem_union] at hvU
      rcases hvU with (hA | hB) | hC
      · exact ⟨cA,hcA_ne.1,hcA_ne.2.1,hcA_ne.2.2,hA⟩
      · exact ⟨cB,hcB_ne.1,hcB_ne.2.1,hcB_ne.2.2,hB⟩
      · exact ⟨cC,hcC_ne.1,hcC_ne.2.1,hcC_ne.2.2,hC⟩
    have hdeg:=degI13 L hsize hlin hcov hb4 v
    rw [← hL3_def,hcnt] at hdeg
    by_cases hv5 : v∈cS c3 (c6 5)
    · have hsub4 : ({0,1,5,cu} : Finset (Fin 6))⊆univ.filter fun c : Fin 6=>v∈cS c3 (c6 c):=by
        intro x hx;simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,hvS0⟩
        · exact mem_filter.mpr ⟨mem_univ _,hvS1⟩
        · exact mem_filter.mpr ⟨mem_univ _,hv5⟩
        · exact mem_filter.mpr ⟨mem_univ _,hvu.2.2⟩
      have hc4 : ({0,1,5,cu} : Finset (Fin 6)).card=4:=by
        rw [card_insert_of_notMem (by simp [hcu_ne.symm]),
            card_insert_of_notMem (by simp [hvu.1.symm]),
            card_pair hvu.2.1.symm]
      have hge4 : 4≤ (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=hc4 ▸ card_le_card hsub4
      rw [if_pos hv5];omega
    · have hsub3 : ({0,1,cu} : Finset (Fin 6))⊆univ.filter fun c : Fin 6=>v∈cS c3 (c6 c):=by
        intro x hx;simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,hvS0⟩
        · exact mem_filter.mpr ⟨mem_univ _,hvS1⟩
        · exact mem_filter.mpr ⟨mem_univ _,hvu.2.2⟩
      have hc3' : ({0,1,cu} : Finset (Fin 6)).card=3:=by
        rw [card_insert_of_notMem (by simp [hcu_ne.symm]),card_pair hvu.1.symm]
      have hge3 : 3≤ (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=hc3' ▸ card_le_card hsub3
      rw [if_neg hv5];omega
  have havf_vstar : ∀ S : B13,vstar∉S →
      (L.filter fun e=>e.card=2∧vstar∈e∧Disjoint e S).card=12 - S.card:=by
    intro S hv_nS
    have heq : (L.filter fun e=>e.card=2∧vstar∈e∧Disjoint e S) =
        ((univ.erase vstar) \ S).image fun u=>({vstar,u} : B13):=by
      ext e;simp only [mem_filter,mem_image,mem_sdiff,mem_erase,mem_univ,and_true];constructor
      · rintro ⟨heL,he2,hve,hdisj⟩
        obtain ⟨u,hue,huv⟩:=Finset.exists_mem_ne (by omega : 1 < e.card) vstar
        have he_pair : e={vstar,u}:=by
          have hsub : ({vstar,u} : Finset (Fin 13))⊆e:=by
            intro x hx;rcases mem_insert.mp hx with rfl | hx';exact hve;rw [mem_singleton.mp hx'];exact hue
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv.symm,he2])).symm
        exact ⟨u,⟨huv,fun huS=>disjoint_left.mp hdisj hue huS⟩,he_pair.symm⟩
      · rintro ⟨u,⟨huv,hu_nS⟩,rfl⟩
        obtain ⟨e',he'L,hve',hue'⟩:=hcov vstar u huv.symm
        have he'2 : e'.card=2:=by
          have hge:=hsize e' he'L;by_contra hne
          have : 0 < (L3.filter fun b=>vstar∈b).card :=
            card_pos.mpr ⟨e',mem_filter.mpr ⟨(mL3i hL3_def).mpr ⟨he'L,by omega⟩,hve'⟩⟩
          omega
        have he'_eq : e'={vstar,u}:=by
          have hsub : ({vstar,u} : Finset (Fin 13))⊆e':=by
            intro x hx;rcases mem_insert.mp hx with rfl | hx';exact hve';rw [mem_singleton.mp hx'];exact hue'
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv.symm,he'2])).symm
        refine ⟨he'_eq ▸ he'L,card_pair huv.symm,mem_insert_self _ _,disjoint_left.mpr fun x hx hxS=>?_⟩
        rcases mem_insert.mp hx with rfl | hx'
        · exact hv_nS hxS
        · rw [mem_singleton.mp hx'] at hxS;exact hu_nS hxS
    rw [heq,card_image_of_injective _ (fun u1 u2 h=>by
      have h1 : u1∈({vstar,u2} : Finset (Fin 13)):=h ▸ mem_insert_of_mem (mem_singleton_self u1)
      have h2 : u2∈({vstar,u1} : Finset (Fin 13)):=h.symm ▸ mem_insert_of_mem (mem_singleton_self u2)
      simp only [mem_insert,mem_singleton] at h1 h2
      rcases h1 with rfl | rfl;rcases h2 with rfl | rfl <;> rfl;rfl)]
    have hSsub : S⊆univ.erase vstar:=fun u hu=>mem_erase.mpr ⟨fun h=>hv_nS (h ▸ hu),mem_univ u⟩
    rw [card_sdiff,inter_eq_left.mpr hSsub,card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin]
  let cAct : Fin 6→ Fin 7:=fun i=>⟨i.1,by omega⟩
  let A : Fin 6→ B13:=fun i =>
    match i.1 with
    | 0=>insert vstar (R8∪R6)
    | 1=>insert vstar R8
    | 2=>{vstar}
    | 3=>{vstar}
    | 4=>{vstar}
    | _=>∅
  let need : Fin 13→ ℕ:=fun v =>
    if v=vstar then 5 else if v∈R8 then 2 else if v∈R6 then 1 else 0
  subst hL3_def
  have hprec:=bPDFE L (cS c7) cAct
    (fun a b h=>Fin.ext (Fin.mk.inj h)) need A
    (fun c=>by
      fin_cases c <;> simp only [A,cAct]
      · rw [show (⟨0,by omega⟩ : Fin 7)=0 from rfl,hS7_0];refine disjoint_left.mpr fun v hv hvS=>?_
        rcases mem_insert.mp hv with rfl | hv'
        · exact hv_not_supp (c6 cA) hvS
        · rcases mem_union.mp hv' with h8 | h6
          · exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_left _ hvS))
          · exact (mem_sdiff.mp (mem_filter.mp h6).1).2 (mem_union_left _ (mem_union_left _ hvS))
      · rw [show (⟨1,by omega⟩ : Fin 7)=1 from rfl,hS7_1];refine disjoint_left.mpr fun v hv hvS=>?_
        rcases mem_insert.mp hv with rfl | h8
        · exact hv_not_supp (c6 cB) hvS
        · exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_right _ hvS))
      · rw [show (⟨2,by omega⟩ : Fin 7)=2 from rfl,hS7_2];exact disjoint_singleton_left.mpr (hv_not_supp (c6 cC))
      · exact disjoint_singleton_left.mpr (fun h=>by
          obtain ⟨B,_,hvB⟩:=mcS.mp h
          have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
          omega)
      · exact disjoint_singleton_left.mpr (fun h=>by
          obtain ⟨B,_,hvB⟩:=mcS.mp h
          have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
          omega)
      · exact Finset.disjoint_empty_left _)
    (fun v=>by
      rw [card_filter,Fin.sum_univ_six];dsimp only [A,need]
      by_cases hv : v=vstar
      · subst hv;simp
      · by_cases h8 : v∈R8
        · have h6 : v∉R6:=disjoint_left.mp hR8_nR6 h8
          simp [hv,h8,h6]
        · by_cases h6 : v∈R6
          · simp [hv,h8,h6]
          · simp [hv,h8,h6])
    (fun c=>by
      let U:=univ \ cS c7 (cAct c)
      have hdyn_eq : ∀ (v : Fin 13) (c' : Fin 6),
          ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct c'))).card =
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 (cAct c'))).card:=fun v c'=>by
        congr 1;ext e;simp only [mem_filter,and_assoc]
      fin_cases c
      ·
        have hS0 : cS c7 (cAct ⟨0,by decide⟩)=cS c3 (c6 cA):=hS7_0
        have hU_ge9 : 9≤ U.card:=by
          dsimp only [U];rw [hS0,card_sdiff,inter_univ,card_univ,Fintype.card_fin,cScW6 c3 hc3];omega
        have hAU : A 0⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
          rw [hS0] at hvS;rcases mem_insert.mp hv with rfl | hv'
          · exact hv_not_supp (c6 cA) hvS
          · rcases mem_union.mp hv' with h8 | h6
            · exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_left _ hvS))
            · exact (mem_sdiff.mp (mem_filter.mp h6).1).2 (mem_union_left _ (mem_union_left _ hvS))⟩
        let sc0 (v : Fin 13) : ℕ:=if v=vstar then 8 else if v∈R8 then 5 else 3
        have hsc0_le : ∀ v∈A 0,sc0 v+min (univ.filter fun t' : Fin 6=>t'.1 < 0∧v∉cS c7 (cAct t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6=>0 < t'.1∧v∈A t').card) ≤
            ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct ⟨0,by decide⟩))).card:=by
          intro v hv;rw [hdyn_eq,hS0]
          have hmin0 : (univ.filter fun t' : Fin 6=>t'.1 < 0∧v∉cS c7 (cAct t')).card=0:=by simp
          rw [hmin0,Nat.zero_min,add_zero];dsimp only [sc0]
          by_cases hvs : v=vstar
          · subst hvs;rw [if_pos rfl,havf_vstar _ (hv_not_supp (c6 cA)),cScW6 c3 hc3];omega
          · rw [if_neg hvs]
            have hv_ncA : v∉cS c3 (c6 cA):=by
              have:=(mem_sdiff.mp (hAU hv)).2;rw [hS0] at this;exact this
            have hav:=havf_ab cA hcA_ne.1 hcA_ne.2.1 hwA v hvs hv_ncA
            by_cases h8 : v∈R8
            · rw [if_pos h8];have:=hd2_R8 v h8;omega
            · rw [if_neg h8]
              have h6 : v∈R6:=by
                rcases mem_insert.mp hv with rfl | hv';exact absurd rfl hvs
                rcases mem_union.mp hv' with h8' | h6';exact absurd h8' h8;exact h6'
              have:=hd2_R6 v h6;omega
        have hcap0 : ∀ b : ℕ,((A 0).filter fun v=>sc0 v≤ b).card≤ b:=by
          intro b
          by_cases hb2 : b≤ 2
          · have he : ((A 0).filter fun v=>sc0 v≤ b)=∅:=by
              ext v;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _;dsimp only [sc0];split_ifs <;> omega
            rw [he,card_empty];omega
          · by_cases hb4 : b≤ 4
            · have hsub : ((A 0).filter fun v=>sc0 v≤ b)⊆R6:=fun v hv=>by
                obtain ⟨hvA,hsc⟩:=mem_filter.mp hv;dsimp only [sc0] at hsc
                by_cases hvs : v=vstar;· rw [if_pos hvs] at hsc;omega
                by_cases h8 : v∈R8;· rw [if_neg hvs,if_pos h8] at hsc;omega
                rcases mem_insert.mp hvA with rfl | hv';exact absurd rfl hvs
                rcases mem_union.mp hv' with h8' | h6';exact absurd h8' h8;exact h6'
              exact (card_le_card hsub).trans (by omega)
            · have hle5 : (A 0).card≤ 5:=by
                have hun : R8∪R6⊆R:=union_subset (filter_subset _ _) (filter_subset _ _)
                have h1 : (insert vstar (R8∪R6)).card≤ (R8∪R6).card+1:=card_insert_le _ _
                have h2 : (R8∪R6).card≤ R.card:=card_le_card hun
                change (insert vstar (R8∪R6)).card≤ 5;omega
              exact (card_le_card (filter_subset _ _)).trans (by omega)
        by_cases hUev : U.card % 2=0
        · refine (eSEe (A 0) U sc0 hAU hUev (fun b _=>hcap0 b)).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
            ⟨f,hfi,hAf,fun j=>by
              have hfjA : f j∈A 0:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
              rw [if_pos hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc0_le (f j) hfjA)⟩
        · refine (exists_staircase_enum (A 0) sc0 hcap0).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
            ⟨f,hfi,hAf,fun j=>by
              have hfjA : f j∈A 0:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
              rw [if_neg hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc0_le (f j) hfjA)⟩
      ·
        have hS1 : cS c7 (cAct ⟨1,by decide⟩)=cS c3 (c6 cB):=hS7_1
        have hU_ge9 : 9≤ U.card:=by
          dsimp only [U];rw [hS1,card_sdiff,inter_univ,card_univ,Fintype.card_fin,cScW6 c3 hc3];omega
        have hAU : A 1⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
          rw [hS1] at hvS;rcases mem_insert.mp hv with rfl | h8
          · exact hv_not_supp (c6 cB) hvS
          · exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_right _ hvS))⟩
        let sc1 (v : Fin 13) : ℕ:=if v=vstar then 7 else 4
        have hsc1_le : ∀ v∈A 1,sc1 v+min (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6=>1 < t'.1∧v∈A t').card) ≤
            ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct ⟨1,by decide⟩))).card:=by
          intro v hv;rw [hdyn_eq,hS1]
          have hmin1 : (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t')).card≤ 1:=by
            have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t'))⊆{0}:=by
              intro t ht;rw [mem_singleton];exact Fin.ext (by have:=(mem_filter.mp ht).2.1;omega)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          have hm1 : min (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t')).card
              (need v - 1 - (univ.filter fun t' : Fin 6=>1 < t'.1∧v∈A t').card)≤ 1 :=
            (min_le_left _ _).trans hmin1
          dsimp only [sc1]
          by_cases hvs : v=vstar
          · subst hvs;rw [if_pos rfl,havf_vstar _ (hv_not_supp (c6 cB)),cScW6 c3 hc3];omega
          · rw [if_neg hvs]
            have h8 : v∈R8:=by rcases mem_insert.mp hv with rfl | h8';exact absurd rfl hvs;exact h8'
            have hv_ncB : v∉cS c3 (c6 cB):=by
              have:=(mem_sdiff.mp (hAU hv)).2;rw [hS1] at this;exact this
            have hav:=havf_ab cB hcB_ne.1 hcB_ne.2.1 hwB v hvs hv_ncB
            have:=hd2_R8 v h8;omega
        have hcap1 : ∀ b : ℕ,((A 1).filter fun v=>sc1 v≤ b).card≤ b:=by
          intro b
          by_cases hb3 : b≤ 3
          · have he : ((A 1).filter fun v=>sc1 v≤ b)=∅:=by
              ext v;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _;dsimp only [sc1];split_ifs <;> omega
            rw [he,card_empty];omega
          · by_cases hb4 : b=4
            · subst hb4
              have hsub : ((A 1).filter fun v=>sc1 v≤ 4)⊆R8:=fun v hv=>by
                obtain ⟨hvA,hsc⟩:=mem_filter.mp hv;dsimp only [sc1] at hsc
                by_cases hvs : v=vstar;· rw [if_pos hvs] at hsc;omega
                rcases mem_insert.mp hvA with rfl | h8;exact absurd rfl hvs;exact h8
              exact (card_le_card hsub).trans hR8_card
            · have hle5 : (A 1).card≤ 5:=by
                have h1 : (insert vstar R8).card≤ R8.card+1:=card_insert_le _ _
                change (insert vstar R8).card≤ 5;omega
              exact (card_le_card (filter_subset _ _)).trans (by omega)
        by_cases hUev : U.card % 2=0
        · refine (eSEe (A 1) U sc1 hAU hUev (fun b _=>hcap1 b)).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
            ⟨f,hfi,hAf,fun j=>by
              have hfjA : f j∈A 1:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
              rw [if_pos hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc1_le (f j) hfjA)⟩
        · refine (exists_staircase_enum (A 1) sc1 hcap1).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
            ⟨f,hfi,hAf,fun j=>by
              have hfjA : f j∈A 1:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
              rw [if_neg hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc1_le (f j) hfjA)⟩
      ·
        refine ⟨1,fun _=>vstar,fun a b _=>Subsingleton.elim a b,by ext v;simp [A],fun j=>?_⟩
        dsimp only
        rw [hdyn_eq,show cS c7 (cAct ⟨2,by decide⟩)=cS c3 (c6 cC) from hS7_2,
            havf_vstar _ (hv_not_supp (c6 cC)),cScW6 c3 hc3]
        have hmin2 : min (univ.filter fun t' : Fin 6=>t'.1 < 2∧vstar∉cS c7 (cAct t')).card
            (need vstar - 1 - (univ.filter fun t' : Fin 6=>2 < t'.1∧vstar∈A t').card)≤ 2:=by
          have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 2∧vstar∉cS c7 (cAct t'))⊆{0,1}:=by
            intro t ht;simp only [mem_insert,mem_singleton];have hlt:=(mem_filter.mp ht).2.1;rcases t with ⟨tv,htv⟩;interval_cases tv <;> simp at hlt ⊢
          exact (min_le_left _ _).trans ((card_le_card hsub).trans (by decide))
        have hj0 : j.1=0:=by omega
        split_ifs <;> omega
      ·
        refine ⟨1,fun _=>vstar,fun a b _=>Subsingleton.elim a b,by ext v;simp [A],fun j=>?_⟩
        dsimp only
        rw [hdyn_eq,havf_vstar _ (fun h=>by
          obtain ⟨B,_,hvB⟩:=mcS.mp h
          have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
          omega)]
        have hS3 : (cS c7 (cAct ⟨3,by decide⟩)).card=6:=hS7_3_card
        have hmin3 : min (univ.filter fun t' : Fin 6=>t'.1 < 3∧vstar∉cS c7 (cAct t')).card
            (need vstar - 1 - (univ.filter fun t' : Fin 6=>3 < t'.1∧vstar∈A t').card)≤ 3:=by
          have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 3∧vstar∉cS c7 (cAct t'))⊆{0,1,2}:=by
            intro t ht;simp only [mem_insert,mem_singleton];have hlt:=(mem_filter.mp ht).2.1;rcases t with ⟨tv,htv⟩;interval_cases tv <;> simp at hlt ⊢
          exact (min_le_left _ _).trans ((card_le_card hsub).trans (by decide))
        have hj0 : j.1=0:=by omega
        split_ifs <;> omega
      ·
        refine ⟨1,fun _=>vstar,fun a b _=>Subsingleton.elim a b,by ext v;simp [A],fun j=>?_⟩
        dsimp only
        rw [hdyn_eq,havf_vstar _ (fun h=>by
          obtain ⟨B,_,hvB⟩:=mcS.mp h
          have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
          omega)]
        have hS4 : (cS c7 (cAct ⟨4,by decide⟩)).card=6:=hS7_4_card
        have hmin4 : min (univ.filter fun t' : Fin 6=>t'.1 < 4∧vstar∉cS c7 (cAct t')).card
            (need vstar - 1 - (univ.filter fun t' : Fin 6=>4 < t'.1∧vstar∈A t').card)≤ 4:=by
          have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 4∧vstar∉cS c7 (cAct t'))⊆{0,1,2,3}:=by
            intro t ht;simp only [mem_insert,mem_singleton];have hlt:=(mem_filter.mp ht).2.1;rcases t with ⟨tv,htv⟩;interval_cases tv <;> simp at hlt ⊢
          exact (min_le_left _ _).trans ((card_le_card hsub).trans (by decide))
        have hj0 : j.1=0:=by omega
        split_ifs <;> omega
      ·
        exact ⟨0,Fin.elim0,fun a=>a.elim0,by ext v;simp [A],fun j=>j.elim0⟩)
  obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
  have hN0_last : N0 6=∅:=hN0_empty 6 fun i h=>by have:=congrArg Fin.val h;dsimp [cAct] at this;omega
  have hN0_disjB : ∀ B : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c7 B),Disjoint B.1 e:=fun B e he =>
    (hN0_disjS (c7 B) e he).symm.mono_left fun x hx=>mcS.mpr ⟨B,rfl,hx⟩
  have hrem : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card ≤
      (L.filter fun e=>e.card=2∧v∈e).card - need v:=fun v=>by
    have hc:=hN0_cov v
    have hp : ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card +
        ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion N0).card =
        (L.filter fun e=>e.card=2∧v∈e).card:=by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
    omega
  exact cKSS L hMcore 7 (by decide) c7 hc7 6 vstar
    (fun B hBc hvB=>hv_not_supp (c6 5) (hS7_6 ▸ mcS.mpr ⟨B,hBc,hvB⟩))
    (by
      have heq : (univ.filter fun v : Fin 13 =>
          ∃ B : ↑(L.filter fun b=>3≤ b.card),c7 B=6∧v∈B.1)=cS c3 (c6 5):=by
        rw [← hS7_6];ext v;simp [mcS]
      rw [heq,hS5_card];decide)
    N0 hN0_sub hN0_match hN0_disjB hN0_last
    (by have:=hrem vstar;dsimp only [need] at this;rw [if_pos rfl,hd2_vstar] at this;omega)
    (fun v hvne=>by
      have hr:=hrem v;dsimp only [need] at hr;rw [if_neg hvne] at hr
      by_cases h8 : v∈R8
      · rw [if_pos h8] at hr;have:=hd2_R8 v h8;omega
      · by_cases h6 : v∈R6
        · rw [if_neg h8,if_pos h6] at hr;have:=hd2_R6 v h6;omega
        · have hvnR : v∉R:=fun hvR=>by
            by_cases hv5 : v∈cS c3 (c6 5)
            · exact h6 (mem_filter.mpr ⟨hvR,hv5⟩)
            · exact h8 (mem_filter.mpr ⟨hvR,hv5⟩)
          have ho:=hd2_other v hvne hvnR;rw [if_neg h8,if_neg h6] at hr;split_ifs at ho <;> omega)
    (fun B hBc v hv=>by
      have hv5 : v∈cS c3 (c6 5):=hS7_6 ▸ mcS.mpr ⟨B,hBc,hv⟩
      have hvne : v≠vstar:=fun h=>hv_not_supp (c6 5) (h ▸ hv5)
      have hr:=hrem v;dsimp only [need] at hr;rw [if_neg hvne] at hr
      have hvn8 : v∉R8:=fun h=>(mem_filter.mp h).2 hv5
      rw [if_neg hvn8] at hr
      by_cases h6 : v∈R6
      · rw [if_pos h6] at hr;have:=hd2_R6 v h6;omega
      · have hvnR : v∉R:=fun hvR=>h6 (mem_filter.mpr ⟨hvR,hv5⟩)
        have ho:=hd2_other v hvne hvnR;rw [if_pos hv5] at ho;rw [if_neg h6] at hr;omega)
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
private lemma tPR (L : Finset B13) {k : ℕ}
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (Vact : B13) (c1 c2 : Fin k) (hne : c1≠c2) (hlb : ℕ)
    (hhlb : hlb≤ (cS f c1∩cS f c2).card) :
    (Vact.filter fun v=>v∈cS f c1∧v∈cS f c2).card≤ cSzK f c1*cSzK f c2∧
    (Vact.filter fun v=>v∉cS f c1∧v∉cS f c2).card ≤
      13 - cWtK f c1 - cWtK f c2+cSzK f c1*cSzK f c2∧
    (Vact.filter fun v=>v∈cS f c1∧v∉cS f c2).card≤ cWtK f c1 - hlb∧
    (Vact.filter fun v=>v∉cS f c1∧v∈cS f c2).card≤ cWtK f c2 - hlb:=by
  let L3:=L.filter fun b=>3≤ b.card
  have hw1:=cScWK f hf c1
  have hw2:=cScWK f hf c2
  have hinter_le : (cS f c1∩cS f c2).card≤ cSzK f c1*cSzK f c2:=by
    let C1:=univ.filter fun A : ↑L3=>f A=c1
    let C2:=univ.filter fun B : ↑L3=>f B=c2
    have hsub : cS f c1∩cS f c2⊆C1.biUnion fun A=>C2.biUnion fun B=>A.1∩B.1:=by
      intro v hv
      obtain ⟨A,hA,hvA⟩:=mcS.mp (mem_inter.mp hv).1
      obtain ⟨B,hB,hvB⟩:=mcS.mp (mem_inter.mp hv).2
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,
        mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩,mem_inter.mpr ⟨hvA,hvB⟩⟩⟩
    calc (cS f c1∩cS f c2).card
        ≤ (C1.biUnion fun A=>C2.biUnion fun B=>A.1∩B.1).card:=card_le_card hsub
      _≤ ∑ A∈C1,(C2.biUnion fun B=>A.1∩B.1).card:=card_biUnion_le
      _≤ ∑ A∈C1,∑ B∈C2,(A.1∩B.1).card:=sum_le_sum fun A _=>card_biUnion_le
      _≤ ∑ _A∈C1,∑ _B∈C2,1:=sum_le_sum fun A hA=>sum_le_sum fun B hB=>by
            have hAB : A.1≠B.1:=fun heq=>hne ((mem_filter.mp hA).2.symm.trans ((congrArg f (Subtype.ext heq)).trans (mem_filter.mp hB).2))
            exact hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 hAB
      _=C1.card*C2.card:=by rw [sum_congr rfl fun _ _=>by rw [sum_const,smul_eq_mul,mul_one],sum_const,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩
  · exact (card_le_card fun v hv=>mem_inter.mpr (mem_filter.mp hv).2).trans hinter_le
  · have hsub : (Vact.filter fun v=>v∉cS f c1∧v∉cS f c2) ⊆
        univ \ (cS f c1∪cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,by simp [(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
    have hun:=card_union_add_card_inter (cS f c1) (cS f c2)
    have hsd : (univ \ (cS f c1∪cS f c2)).card=13 - (cS f c1∪cS f c2).card:=by
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hle:=card_le_card hsub
    omega
  · have hsub : (Vact.filter fun v=>v∈cS f c1∧v∉cS f c2) ⊆
        cS f c1 \ (cS f c1∩cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp hv).2.1,fun h=>(mem_filter.mp hv).2.2 (mem_inter.mp h).2⟩
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_eq_left.mpr inter_subset_left,hw1] at hle;omega
  · have hsub : (Vact.filter fun v=>v∉cS f c1∧v∈cS f c2) ⊆
        cS f c2 \ (cS f c1∩cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp hv).2.2,fun h=>(mem_filter.mp hv).2.1 (mem_inter.mp h).1⟩
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_eq_left.mpr inter_subset_right,hw2] at hle;omega
private lemma tc_avail_ge_of_hits (L : Finset B13) {k : ℕ}
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (v : Fin 13) (c : Fin k) (hvnc : v∉cS f c)
    (Fhit : Finset (Fin k))
    (hFhit : ∀ a∈Fhit,∃ A : ↑(L.filter fun b=>3≤ b.card),f A=a∧v∈A.1∧(A.1∩cS f c).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fhit.card ≤
      cWtK f c+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f c)).card:=by
  let Sc:=cS f c
  have hSc_card : Sc.card=cWtK f c:=cScWK f hf c
  let Ehit:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>(e∩Sc).Nonempty
  have hpart : (L.filter fun e=>e.card=2∧v∈e).card =
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc).card+Ehit.card:=by
    have hdj : Disjoint (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc) Ehit :=
      disjoint_left.mpr fun e h1 h2=>(mem_filter.mp h2).2.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2.2.2)
    have hu : (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc)∪Ehit=L.filter fun e=>e.card=2∧v∈e:=by
      ext e;simp only [Ehit,mem_union,mem_filter];constructor
      · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
      · rintro ⟨hL,h2,hv⟩;by_cases hd : Disjoint e Sc
        · exact Or.inl ⟨hL,h2,hv,hd⟩
        · exact Or.inr ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr fun he=>hd (disjoint_iff_inter_eq_empty.mpr he)⟩
    rw [← hu,card_union_of_disjoint hdj]
  let gE : ↑Ehit→ Fin 13:=fun e=>((mem_filter.mp e.2).2).choose
  let gF : ↑Fhit→ Fin 13:=fun a=>((hFhit a.1 a.2).choose_spec.2.2).choose
  have hgE_in : ∀ e : ↑Ehit,gE e∈e.1∧gE e∈Sc:=fun e=>mem_inter.mp ((mem_filter.mp e.2).2).choose_spec
  have hgF_in : ∀ a : ↑Fhit,gF a∈(hFhit a.1 a.2).choose.1∧gF a∈Sc:=fun a =>
    mem_inter.mp ((hFhit a.1 a.2).choose_spec.2.2).choose_spec
  have hgE_inj : Function.Injective gE:=fun e1 e2 heq=>Subtype.ext <| by
    by_contra hne
    have hvne : v≠gE e1:=fun h=>hvnc (h ▸ (hgE_in e1).2)
    have hsub : ({v,gE e1} : B13)⊆e1.1∩e2.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e1.2).1).2.2,(mem_filter.mp (mem_filter.mp e2.2).1).2.2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgE_in e1).1,heq ▸ (hgE_in e2).1⟩
    have hc:=(card_le_card hsub).trans (hlin e1.1 (mem_filter.mp (mem_filter.mp e1.2).1).1 e2.1 (mem_filter.mp (mem_filter.mp e2.2).1).1 hne)
    rw [card_pair hvne] at hc;omega
  have hgF_inj : Function.Injective gF:=fun a1 a2 heq=>Subtype.ext <| by
    by_contra hne
    let A1:=(hFhit a1.1 a1.2).choose;let A2:=(hFhit a2.1 a2.2).choose
    have hA12 : A1.1≠A2.1:=fun h=>hne ((hFhit a1.1 a1.2).choose_spec.1.symm.trans ((congrArg f (Subtype.ext h)).trans (hFhit a2.1 a2.2).choose_spec.1))
    have hvne : v≠gF a1:=fun h=>hvnc (h ▸ (hgF_in a1).2)
    have hsub : ({v,gF a1} : B13)⊆A1.1∩A2.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(hFhit a1.1 a1.2).choose_spec.2.1,(hFhit a2.1 a2.2).choose_spec.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgF_in a1).1,heq ▸ (hgF_in a2).1⟩
    have hc:=(card_le_card hsub).trans (hlin A1.1 (mem_filter.mp A1.2).1 A2.1 (mem_filter.mp A2.2).1 hA12)
    rw [card_pair hvne] at hc;omega
  have hdisj_img : Disjoint (Ehit.attach.image gE) (Fhit.attach.image gF):=disjoint_left.mpr fun u h1 h2=>by
    obtain ⟨e,_,rfl⟩:=mem_image.mp h1
    obtain ⟨a,_,heq⟩:=mem_image.mp h2
    let A:=(hFhit a.1 a.2).choose
    have hne : e.1≠A.1:=fun h=>by
      have h2e:=(mem_filter.mp (mem_filter.mp e.2).1).2.1
      have h3A:=(mem_filter.mp A.2).2;rw [h] at h2e;omega
    have hvne : v≠gE e:=fun h=>hvnc (h ▸ (hgE_in e).2)
    have hsub : ({v,gE e} : B13)⊆e.1∩A.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e.2).1).2.2,(hFhit a.1 a.2).choose_spec.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgE_in e).1,heq ▸ (hgF_in a).1⟩
    have hc:=(card_le_card hsub).trans (hlin e.1 (mem_filter.mp (mem_filter.mp e.2).1).1 A.1 (mem_filter.mp A.2).1 hne)
    rw [card_pair hvne] at hc;omega
  have hun_sub : (Ehit.attach.image gE)∪(Fhit.attach.image gF)⊆Sc :=
    union_subset (image_subset_iff.mpr fun e _=>(hgE_in e).2) (image_subset_iff.mpr fun a _=>(hgF_in a).2)
  have hle:=card_le_card hun_sub
  rw [card_union_of_disjoint hdisj_img,card_image_of_injective _ hgE_inj,card_image_of_injective _ hgF_inj,
      card_attach,card_attach,hSc_card] at hle
  dsimp only [Sc] at hpart;omega
private lemma havf_vstar_eq (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (vstar : Fin 13)
    (hvstar0 : ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card=0)
    (S : B13) (hv_nS : vstar∉S) :
    (L.filter fun e=>e.card=2∧vstar∈e∧Disjoint e S).card=12 - S.card:=by
  have heq : (L.filter fun e=>e.card=2∧vstar∈e∧Disjoint e S) =
      ((univ.erase vstar) \ S).image fun u=>({vstar,u} : B13):=by
    ext e;simp only [mem_filter,mem_image,mem_sdiff,mem_erase,mem_univ,and_true];constructor
    · rintro ⟨heL,he2,hve,hdisj⟩
      obtain ⟨u,hue,huv⟩:=Finset.exists_mem_ne (by omega : 1 < e.card) vstar
      have he_pair : e={vstar,u} :=
        (eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hue))
          (by rw [card_pair huv.symm,he2])).symm
      exact ⟨u,⟨huv,fun huS=>disjoint_left.mp hdisj hue huS⟩,he_pair.symm⟩
    · rintro ⟨u,⟨huv,hu_nS⟩,rfl⟩
      obtain ⟨e',he'L,hve',hue'⟩:=hcov vstar u huv.symm
      have he'2 : e'.card=2:=by
        have hge:=hsize e' he'L;by_contra hne
        have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card :=
          card_pos.mpr ⟨e',mem_filter.mpr ⟨mem_filter.mpr ⟨he'L,by omega⟩,hve'⟩⟩
        omega
      have he'_eq : e'={vstar,u} :=
        (eq_of_subset_of_card_le (insert_subset hve' (singleton_subset_iff.mpr hue'))
          (by rw [card_pair huv.symm,he'2])).symm
      refine ⟨he'_eq ▸ he'L,card_pair huv.symm,mem_insert_self _ _,disjoint_left.mpr fun x hx hxS=>?_⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact hv_nS hxS
      · exact hu_nS (mem_singleton.mp hx' ▸ hxS)
  rw [heq,card_image_of_injective _ (fun u1 u2 h=>by
    have h1 : u1∈({vstar,u2} : Finset (Fin 13)):=h ▸ mem_insert_of_mem (mem_singleton_self u1)
    have h2 : u2∈({vstar,u1} : Finset (Fin 13)):=h.symm ▸ mem_insert_of_mem (mem_singleton_self u2)
    simp only [mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl | rfl;rcases h2 with rfl | rfl <;> rfl;rfl)]
  have hSsub : S⊆univ.erase vstar:=fun u hu=>mem_erase.mpr ⟨fun h=>hv_nS (h ▸ hu),mem_univ u⟩
  rw [card_sdiff,inter_eq_left.mpr hSsub,card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin]
private lemma havf_le4_of_w12_12 (L : Finset B13) {k : ℕ}
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c0 c1 ci : Fin k) (h01 : c0≠c1) (h0i : c0≠ci) (h1i : c1≠ci)
    (hsz0 : cSzK c3 c0=4) (hsz1 : cSzK c3 c1=4)
    (vstar : Fin 13) (hvstar_nSci : vstar∉cS c3 ci)
    (hS0_eq : cS c3 c0=univ.erase vstar)
    (hS1_eq : cS c3 c1=univ.erase vstar)
    (hwi : cWtK c3 ci≤ 4)
    (v : Fin 13) (hvne : v≠vstar) (hvnc : v∉cS c3 ci) :
    (L.filter fun e=>e.card=2∧v∈e).card ≤
      (if cWtK c3 ci=4 then 2 else 3) +
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 ci)).card:=by
  by_cases h4 : cWtK c3 ci=4
  · rw [if_pos h4]
    have hci_sz1 : cSzK c3 ci=1:=by
      let cl:=univ.filter fun X : ↑(L.filter fun b=>3≤ b.card)=>c3 X=ci
      have hge : 3*cl.card≤ cWtK c3 ci:=by
        calc 3*cl.card=∑ _X∈cl,3:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ ∑ X∈cl,X.1.card:=sum_le_sum fun X _=>(mem_filter.mp X.2).2
      have hpos : 0 < cl.card:=by
        by_contra h0;have hemp : cl=∅:=card_eq_zero.mp (by omega)
        have : cWtK c3 ci=0:=by dsimp only [cWtK];change ∑ X∈cl,X.1.card=0;rw [hemp,sum_empty]
        omega
      change cl.card=1;omega
    obtain ⟨Bci,hBci_eq⟩:=card_eq_one.mp hci_sz1
    have hBci_mem : Bci∈univ.filter (fun X=>c3 X=ci) :=
      hBci_eq.symm ▸ mem_singleton_self Bci
    have hBci_c : c3 Bci=ci:=(mem_filter.mp hBci_mem).2
    have hBci_card : Bci.1.card=4:=by
      have : cWtK c3 ci=Bci.1.card:=by dsimp only [cWtK];rw [hBci_eq,sum_singleton]
      omega
    have hSci_eq : cS c3 ci=Bci.1:=by
      ext x;simp only [mcS];constructor
      · rintro ⟨X,hXc,hxX⟩
        have hXm : X∈({Bci} : Finset _):=hBci_eq ▸ mem_filter.mpr ⟨mem_univ X,hXc⟩
        exact (mem_singleton.mp hXm) ▸ hxX
      · intro hx;exact ⟨Bci,hBci_c,hx⟩
    have hall_hit : ∀ (ck : Fin k),cSzK c3 ck=4→ cS c3 ck=univ.erase vstar→ ck≠ci →
        ∀ A,c3 A=ck→ (A.1∩cS c3 ci).Nonempty:=by
      intro ck hszk hSk hne A hAc
      let clsk:=univ.filter fun X=>c3 X=ck
      have hdisj : (clsk : Set (↑(L.filter fun b=>3≤ b.card))).PairwiseDisjoint (fun X=>X.1∩Bci.1):=fun X hX Y hY hXY =>
        disjoint_left.mpr fun u huX huY=>hc3 X Y hXY ⟨u,mem_inter.mpr ⟨(mem_inter.mp huX).1,(mem_inter.mp huY).1⟩⟩
          ((mem_filter.mp (Finset.mem_coe.mp hX)).2.trans (mem_filter.mp (Finset.mem_coe.mp hY)).2.symm)
      have hbi : clsk.biUnion (fun X=>X.1∩Bci.1)=Bci.1:=by
        ext u;simp only [mem_biUnion,mem_inter];constructor
        · rintro ⟨_,_,_,hu⟩;exact hu
        · intro hu
          have huSk : u∈cS c3 ck:=hSk ▸ mem_erase.mpr ⟨fun h=>hvstar_nSci (h ▸ hSci_eq ▸ hu),mem_univ u⟩
          obtain ⟨X,hXc,huX⟩:=mcS.mp huSk
          exact ⟨X,mem_filter.mpr ⟨mem_univ _,hXc⟩,huX,hu⟩
      have hsum4 : ∑ X∈clsk,(X.1∩Bci.1).card=4:=by
        rw [← card_biUnion hdisj,hbi,hBci_card]
      have hle1 : ∀ X∈clsk,(X.1∩Bci.1).card≤ 1:=fun X hX=>by
        have hneXB : X.1≠Bci.1:=fun h=>hne ((mem_filter.mp hX).2.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBci_c))
        exact hlin X.1 (mem_filter.mp X.2).1 Bci.1 (mem_filter.mp Bci.2).1 hneXB
      have hAm : A∈clsk:=mem_filter.mpr ⟨mem_univ _,hAc⟩
      have hsp:=add_sum_erase clsk (fun X=>(X.1∩Bci.1).card) hAm
      have hrest : ∑ X∈clsk.erase A,(X.1∩Bci.1).card≤ 3:=by
        calc _≤ ∑ _X∈clsk.erase A,1:=sum_le_sum fun X hX=>hle1 X (mem_of_mem_erase hX)
          _=(clsk.erase A).card:=by rw [sum_const,smul_eq_mul,mul_one]
          _=3:=by rw [card_erase_of_mem hAm];exact show clsk.card - 1=3 by rw [show clsk.card=4 from hszk]
      rw [hSci_eq];exact card_pos.mp (by omega)
    have hF:=tc_avail_ge_of_hits L hlin c3 hc3 v ci hvnc ({c0,c1} : Finset (Fin k)) fun a ha=>by
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with ha | ha <;> rw [ha]
      · obtain ⟨B0,hB0c,hvB0⟩:=mcS.mp (hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩)
        exact ⟨B0,hB0c,hvB0,hall_hit c0 hsz0 hS0_eq h0i B0 hB0c⟩
      · obtain ⟨B1,hB1c,hvB1⟩:=mcS.mp (hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩)
        exact ⟨B1,hB1c,hvB1,hall_hit c1 hsz1 hS1_eq h1i B1 hB1c⟩
    rw [card_pair h01,h4] at hF;omega
  · rw [if_neg h4]
    have hF:=tc_avail_ge_of_hits L hlin c3 hc3 v ci hvnc ∅ (fun _ h=>absurd h (notMem_empty _))
    simp only [card_empty,add_zero] at hF;omega
set_option maxHeartbeats 1200000 in
private theorem c6W12 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter (fun b=>3≤ b.card),a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin 6)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c6 : Fin 6→ Fin 6) (hc6_inj : Function.Injective c6)
    (hsz0 : cSz6 c3 (c6 0)=4) (hw0 : cWt6 c3 (c6 0)=12)
    (hsz1 : cSz6 c3 (c6 1)=4) (hw1 : cWt6 c3 (c6 1)=12)
    (hsz5 : cSz6 c3 (c6 5)=1) (hw5 : cWt6 c3 (c6 5)≤ 4)
    (cA cB cC : Fin 6) (hcA_ne : cA≠0∧cA≠1∧cA≠5) (hcB_ne : cB≠0∧cB≠1∧cB≠5)
    (hcC_ne : cC≠0∧cC≠1∧cC≠5) (hAB : cA≠cB) (hAC : cA≠cC) (hBC : cB≠cC)
    (hwA : cWt6 c3 (c6 cA)≤ 4) (hwB : cWt6 c3 (c6 cB)≤ 4) (hwC : cWt6 c3 (c6 cC)≤ 8)
    (hun8 : 8≤ (cS c3 (c6 cA)∪cS c3 (c6 cB)∪cS c3 (c6 cC)).card)
    (vstar : Fin 13) (hvstar0 : ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card=0) :
    False:=by
  by_cases hw5_3 : cWt6 c3 (c6 5)=3
  · exact close_k6_w12_12_m0 L rfl hsize hlin hcov hb4 hMcore c3 hc3 c6 hc6_inj
      hsz0 hw0 hsz1 hw1 hw5_3 cA cB cC hcA_ne hcB_ne hcC_ne hAB hAC hBC hwA hwB hwC hun8 vstar hvstar0
  ·
    have hw5_4 : cWt6 c3 (c6 5)=4:=by
      have hge3 : 3≤ cWt6 c3 (c6 5):=by
        obtain ⟨B,hB⟩:=card_pos.mp (by omega : 0 < cSz6 c3 (c6 5))
        have:=single_le_sum (f:=fun X : ↑(L.filter fun b=>3≤ b.card)=>X.1.card) (fun _ _=>Nat.zero_le _) hB
        have:=(mem_filter.mp B.2).2;dsimp only [cWt6];omega
      omega
    have hc6_bij : Function.Bijective c6:=Finite.injective_iff_bijective.mp hc6_inj
    have hv_not_supp : ∀ c : Fin 6,vstar∉cS c3 c:=fun c h=>by
      obtain ⟨B,_,hvB⟩:=mcS.mp h
      have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩
      omega
    have hS0_eq : cS c3 (c6 0)=univ.erase vstar :=
      eq_of_subset_of_card_le (fun v hv=>mem_erase.mpr ⟨fun h=>hv_not_supp (c6 0) (h ▸ hv),mem_univ v⟩)
        (by rw [card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin,cScW6 c3 hc3,hw0])
    have hS1_eq : cS c3 (c6 1)=univ.erase vstar :=
      eq_of_subset_of_card_le (fun v hv=>mem_erase.mpr ⟨fun h=>hv_not_supp (c6 1) (h ▸ hv),mem_univ v⟩)
        (by rw [card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin,cScW6 c3 hc3,hw1])
    have hcls_all3 : ∀ c : Fin 6,cSz6 c3 c=4→ cWt6 c3 c=12→ ∀ B : ↑(L.filter fun b=>3≤ b.card),c3 B=c→ B.1.card=3:=by
      intro c hsz hwt B hBc
      have hBm : B∈univ.filter (fun X=>c3 X=c):=mem_filter.mpr ⟨mem_univ _,hBc⟩
      have hsp:=add_sum_erase (univ.filter fun X=>c3 X=c) (fun X=>X.1.card) hBm
      have hrest : 3*((univ.filter fun X=>c3 X=c).erase B).card ≤
          ∑ X∈(univ.filter fun X=>c3 X=c).erase B,X.1.card:=by
        calc _=∑ _X∈(univ.filter fun X=>c3 X=c).erase B,3:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ _:=sum_le_sum fun X _=>(mem_filter.mp X.2).2
      have her : ((univ.filter fun X=>c3 X=c).erase B).card=3:=by rw [card_erase_of_mem hBm];unfold cSz6 at hsz;omega
      have hB3:=(mem_filter.mp B.2).2;unfold cWt6 at hwt;omega
    let cls0:=univ.filter fun B : ↑(L.filter fun b=>3≤ b.card)=>c3 B=c6 0
    obtain ⟨cls0a,h0a_sub,h0a_card⟩:=exists_subset_card_eq (show 2≤ cls0.card by dsimp only [cls0];unfold cSz6 at hsz0;omega)
    let cls0b:=cls0 \ cls0a
    have h0b_card : cls0b.card=2:=by rw [card_sdiff,inter_eq_left.mpr h0a_sub,show cls0.card=4 from hsz0,h0a_card]
    have h6_cov : ∀ x : Fin 6,x=0∨x=1∨x=5∨x=cA∨x=cB∨x=cC:=by
      intro x;let S : Finset (Fin 6):={0,1,5,cA,cB,cC}
      have hSc : S.card=6:=by
        dsimp only [S]
        rw [card_insert_of_notMem (by simp [hcA_ne.1.symm,hcB_ne.1.symm,hcC_ne.1.symm]),
            card_insert_of_notMem (by simp [hcA_ne.2.1.symm,hcB_ne.2.1.symm,hcC_ne.2.1.symm]),
            card_insert_of_notMem (by simp [hcA_ne.2.2.symm,hcB_ne.2.2.symm,hcC_ne.2.2.symm]),
            card_insert_of_notMem (by simp [hAB,hAC]),card_pair hBC]
      have hsu : S=univ:=eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,hSc])
      have hxS : x∈S:=hsu ▸ mem_univ x;simp only [S,mem_insert,mem_singleton] at hxS;exact hxS
    let c7 : ↑(L.filter fun b=>3≤ b.card)→ Fin 7:=fun B =>
      if c3 B=c6 cA then 0 else if c3 B=c6 cB then 1 else if c3 B=c6 cC then 2
      else if c3 B=c6 0 then (if B∈cls0a then 3 else 4) else if c3 B=c6 1 then 5 else 6
    have hc7 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c7 A≠c7 B:=fun A B hAB' hint heq=>by
      have hcases : ∀ X,(c7 X=0→ c3 X=c6 cA)∧(c7 X=1→ c3 X=c6 cB)∧(c7 X=2→ c3 X=c6 cC)∧
          (c7 X=3→ c3 X=c6 0)∧(c7 X=4→ c3 X=c6 0)∧(c7 X=5→ c3 X=c6 1)∧(c7 X=6→ c3 X=c6 5):=fun X=>by
        dsimp only [c7]
        by_cases hA : c3 X=c6 cA;· rw [if_pos hA];refine ⟨fun _=>hA,?_,?_,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
        rw [if_neg hA]
        by_cases hB : c3 X=c6 cB;· rw [if_pos hB];refine ⟨?_,fun _=>hB,?_,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
        rw [if_neg hB]
        by_cases hC : c3 X=c6 cC;· rw [if_pos hC];refine ⟨?_,?_,fun _=>hC,?_,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
        rw [if_neg hC]
        by_cases h0 : c3 X=c6 0
        · rw [if_pos h0];by_cases ha : X∈cls0a
          · rw [if_pos ha];refine ⟨?_,?_,?_,fun _=>h0,?_,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
          · rw [if_neg ha];refine ⟨?_,?_,?_,?_,fun _=>h0,?_,?_⟩ <;> (intro h;exact absurd h (by decide))
        rw [if_neg h0]
        by_cases h1 : c3 X=c6 1;· rw [if_pos h1];refine ⟨?_,?_,?_,?_,?_,fun _=>h1,?_⟩ <;> (intro h;exact absurd h (by decide))
        rw [if_neg h1];refine ⟨?_,?_,?_,?_,?_,?_,fun _=>?_⟩
        all_goals try (intro h;exact absurd h (by decide))
        obtain ⟨i,hi⟩:=hc6_bij.2 (c3 X)
        have hi5 : i=5:=by
          have:=h6_cov i
          have hnA : i≠cA:=fun h=>hA (hi.symm.trans (congrArg c6 h))
          have hnB : i≠cB:=fun h=>hB (hi.symm.trans (congrArg c6 h))
          have hnC : i≠cC:=fun h=>hC (hi.symm.trans (congrArg c6 h))
          have hn0 : i≠0:=fun h=>h0 (hi.symm.trans (congrArg c6 h))
          have hn1 : i≠1:=fun h=>h1 (hi.symm.trans (congrArg c6 h))
          simp [hnA,hnB,hnC,hn0,hn1] at this;exact this
        exact hi.symm.trans (congrArg c6 hi5)
      have h7 : c7 A=0∨c7 A=1∨c7 A=2∨c7 A=3∨c7 A=4∨c7 A=5∨c7 A=6:=by
        rcases c7 A with ⟨v,hv⟩;interval_cases v <;> simp
      have hA:=hcases A;have hB:=hcases B
      rcases h7 with h | h | h | h | h | h | h
      · exact hc3 A B hAB' hint ((hA.1 h).trans (hB.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.1 h).trans (hB.2.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.2.1 h).trans (hB.2.2.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.2.2.1 h).trans (hB.2.2.2.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.2.2.2.1 h).trans (hB.2.2.2.2.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.1 (heq.symm.trans h)).symm)
      · exact hc3 A B hAB' hint ((hA.2.2.2.2.2.2 h).trans (hB.2.2.2.2.2.2 (heq.symm.trans h)).symm)
    have hS7_0 : cS c7 0=cS c3 (c6 cA):=by
      ext v;simp only [mcS,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA
        all_goals try exact absurd hB (by decide)
        exact ⟨B,hA,hv⟩
      · rintro ⟨B,hB,hv⟩;exact ⟨B,by rw [if_pos hB],hv⟩
    have hS7_1 : cS c7 1=cS c3 (c6 cB):=by
      ext v;simp only [mcS,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB'
        all_goals try exact absurd hB (by decide)
        exact ⟨B,hB',hv⟩
      · rintro ⟨B,hB,hv⟩;exact ⟨B,by rw [if_neg (fun h=>hAB (hc6_inj (h.symm.trans hB))),if_pos hB],hv⟩
    have hS7_2 : cS c7 2=cS c3 (c6 cC):=by
      ext v;simp only [mcS,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC
        all_goals try exact absurd hB (by decide)
        exact ⟨B,hC,hv⟩
      · rintro ⟨B,hB,hv⟩;exact ⟨B,by rw [if_neg (fun h=>hAC (hc6_inj (h.symm.trans hB))),if_neg (fun h=>hBC (hc6_inj (h.symm.trans hB))),if_pos hB],hv⟩
    have hS7_3_card : (cS c7 3).card=6:=by
      have heq : cS c7 3=cls0a.biUnion fun B=>B.1:=by
        ext v;simp only [mcS,mem_biUnion,c7];constructor
        · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a
          all_goals try exact absurd hB (by decide)
          exact ⟨B,h0a,hv⟩
        · rintro ⟨B,h0a,hv⟩
          have h0 : c3 B=c6 0:=(mem_filter.mp (h0a_sub h0a)).2
          exact ⟨B,by rw [if_neg (fun h=>hcA_ne.1 (hc6_inj (h.symm.trans h0))),if_neg (fun h=>hcB_ne.1 (hc6_inj (h.symm.trans h0))),if_neg (fun h=>hcC_ne.1 (hc6_inj (h.symm.trans h0))),if_pos h0,if_pos h0a],hv⟩
      have hdisj : (cls0a : Set _).PairwiseDisjoint (fun B : ↑(L.filter fun b=>3≤ b.card)=>B.1):=fun A hA B hB hne =>
        disjoint_left.mpr fun u huA huB=>hc3 A B hne ⟨u,mem_inter.mpr ⟨huA,huB⟩⟩
          ((mem_filter.mp (h0a_sub hA)).2.trans (mem_filter.mp (h0a_sub hB)).2.symm)
      rw [heq,card_biUnion hdisj,sum_congr rfl fun B hB=>hcls_all3 (c6 0) hsz0 hw0 B (mem_filter.mp (h0a_sub hB)).2,sum_const,smul_eq_mul,h0a_card]
    have hS7_4_card : (cS c7 4).card=6:=by
      have heq : cS c7 4=cls0b.biUnion fun B=>B.1:=by
        ext v;simp only [mcS,mem_biUnion,c7];constructor
        · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a
          all_goals try exact absurd hB (by decide)
          exact ⟨B,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h0⟩,h0a⟩,hv⟩
        · rintro ⟨B,h0b,hv⟩
          have h0 : c3 B=c6 0:=(mem_filter.mp (mem_sdiff.mp h0b).1).2
          exact ⟨B,by rw [if_neg (fun h=>hcA_ne.1 (hc6_inj (h.symm.trans h0))),if_neg (fun h=>hcB_ne.1 (hc6_inj (h.symm.trans h0))),if_neg (fun h=>hcC_ne.1 (hc6_inj (h.symm.trans h0))),if_pos h0,if_neg (mem_sdiff.mp h0b).2],hv⟩
      have hdisj : (cls0b : Set _).PairwiseDisjoint (fun B : ↑(L.filter fun b=>3≤ b.card)=>B.1):=fun A hA B hB hne =>
        disjoint_left.mpr fun u huA huB=>hc3 A B hne ⟨u,mem_inter.mpr ⟨huA,huB⟩⟩
          ((mem_filter.mp (mem_sdiff.mp hA).1).2.trans (mem_filter.mp (mem_sdiff.mp hB).1).2.symm)
      rw [heq,card_biUnion hdisj,sum_congr rfl fun B hB=>hcls_all3 (c6 0) hsz0 hw0 B (mem_filter.mp (mem_sdiff.mp hB).1).2,sum_const,smul_eq_mul,h0b_card]
    have hS7_6 : cS c7 6=cS c3 (c6 5):=by
      ext v;simp only [mcS,c7];constructor
      · rintro ⟨B,hB,hv⟩;split_ifs at hB with hA hB' hC h0 h0a h1
        all_goals try exact absurd hB (by decide)
        obtain ⟨x,hx⟩:=hc6_bij.2 (c3 B)
        rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx.symm h0
        · exact absurd hx.symm h1
        · exact ⟨B,hx.symm,hv⟩
        · exact absurd hx.symm hA
        · exact absurd hx.symm hB'
        · exact absurd hx.symm hC
      · rintro ⟨B,hB,hv⟩
        exact ⟨B,by rw [if_neg (fun h=>hcA_ne.2.2 (hc6_inj (h.symm.trans hB))),if_neg (fun h=>hcB_ne.2.2 (hc6_inj (h.symm.trans hB))),if_neg (fun h=>hcC_ne.2.2 (hc6_inj (h.symm.trans hB))),if_neg (fun h=>absurd (hc6_inj (h.symm.trans hB)) (by decide)),if_neg (fun h=>absurd (hc6_inj (h.symm.trans hB)) (by decide))],hv⟩
    let UABC:=cS c3 (c6 cA)∪cS c3 (c6 cB)∪cS c3 (c6 cC)
    let R:=(univ.erase vstar) \ UABC
    let R8:=R.filter fun v=>v∉cS c3 (c6 5)
    have hR8_card : R8.card≤ 4:=by
      have hUsub : UABC⊆univ.erase vstar:=fun v hv=>mem_erase.mpr ⟨fun h=>by
        subst h;rcases mem_union.mp hv with h1 | hC
        · rcases mem_union.mp h1 with hA | hB;exact hv_not_supp _ hA;exact hv_not_supp _ hB
        · exact hv_not_supp _ hC,mem_univ v⟩
      have hR_le : R.card≤ 4:=by
        have hun8' : 8≤ UABC.card:=hun8
        dsimp only [R]
        rw [card_sdiff,inter_eq_left.mpr hUsub,card_erase_of_mem (mem_univ vstar),card_univ,Fintype.card_fin];omega
      exact (card_le_card (filter_subset _ _)).trans hR_le
    have hv_nR8 : vstar∉R8:=fun h=>(mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
    have hB5_4 : ∀ B : ↑(L.filter fun b=>3≤ b.card),c3 B=c6 5→ B.1.card=4:=by
      obtain ⟨B5,hB5eq⟩:=card_eq_one.mp hsz5
      intro B hBc
      have hBeq : B=B5:=mem_singleton.mp (hB5eq ▸ mem_filter.mpr ⟨mem_univ _,hBc⟩)
      have hwt : cWt6 c3 (c6 5)=B5.1.card:=by dsimp only [cWt6];rw [hB5eq,sum_singleton]
      rw [hBeq];omega
    have hd2_vstar : (L.filter fun e=>e.card=2∧vstar∈e).card=12:=by
      have hdeg:=degI13 L hsize hlin hcov hb4 vstar
      have hd40 : ((L.filter fun b=>b.card=4).filter fun b=>vstar∈b).card=0:=by
        have hsub : ((L.filter fun b=>b.card=4).filter fun b=>vstar∈b)⊆(L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b :=
          fun b hb=>mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩,(mem_filter.mp hb).2⟩
        have:=card_le_card hsub;omega
      omega
    have hd2_le : ∀ v : Fin 13,v≠vstar→ v∉R8 →
        (L.filter fun e=>e.card=2∧v∈e).card≤ if v∈cS c3 (c6 5) then 5 else 6:=by
      intro v hvne hvn8
      have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      have hdeg:=degI13 L hsize hlin hcov hb4 v
      have hcnt : ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card =
          (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
        refine card_bij (fun b hb=>(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
        · intro b hb
          have hs:=(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
          exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,hs.symm,(mem_filter.mp hb).2⟩⟩
        · intro a ha b hb heq
          by_contra hne
          have h1:=(hc6_bij.2 (c3 ⟨a,(mem_filter.mp ha).1⟩)).choose_spec
          have h2:=(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
          exact hc3 ⟨a,(mem_filter.mp ha).1⟩ ⟨b,(mem_filter.mp hb).1⟩ (fun h=>hne (congrArg Subtype.val h))
            ⟨v,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩ (h1.symm.trans ((congrArg c6 heq).trans h2))
        · intro c hc
          obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
          exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hc6_inj ((hc6_bij.2 (c3 B)).choose_spec.trans hBc)⟩
      by_cases hv5 : v∈cS c3 (c6 5)
      · rw [if_pos hv5]
        obtain ⟨B5,hB5c,hvB5⟩:=mcS.mp hv5
        have hd4_ge1 : 1≤ ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card :=
          card_pos.mpr ⟨B5.1,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B5.2).1,hB5_4 B5 hB5c⟩,hvB5⟩⟩
        have hsub3 : ({0,1,5} : Finset (Fin 6))⊆univ.filter fun c=>v∈cS c3 (c6 c):=by
          intro x hx;simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
        have hd3_ge3 : 3≤ ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card:=by
          rw [hcnt];exact le_trans (by decide : 3≤ ({0,1,5} : Finset (Fin 6)).card) (card_le_card hsub3)
        omega
      · rw [if_neg hv5]
        have hvU : v∈UABC:=by
          by_contra hnU;exact hvn8 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne,mem_univ v⟩,hnU⟩,hv5⟩)
        obtain ⟨cu,hcu0,hcu1,hvcu⟩ : ∃ cu : Fin 6,cu≠0∧cu≠1∧v∈cS c3 (c6 cu):=by
          rcases mem_union.mp hvU with h1 | hC
          · rcases mem_union.mp h1 with hA | hB
            · exact ⟨cA,hcA_ne.1,hcA_ne.2.1,hA⟩
            · exact ⟨cB,hcB_ne.1,hcB_ne.2.1,hB⟩
          · exact ⟨cC,hcC_ne.1,hcC_ne.2.1,hC⟩
        have hsub3 : ({0,1,cu} : Finset (Fin 6))⊆univ.filter fun c=>v∈cS c3 (c6 c):=by
          intro x hx;simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
        have hc3' : ({0,1,cu} : Finset (Fin 6)).card=3:=by
          rw [card_insert_of_notMem (by simp [hcu0.symm]),card_pair hcu1.symm]
        have hd3_ge3 : 3≤ ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card:=by
          rw [hcnt];exact hc3'.symm.le.trans (card_le_card hsub3)
        omega
    have hd2_R8 : ∀ v∈R8,(L.filter fun e=>e.card=2∧v∈e).card=8:=by
      intro v hv
      have hvR:=(mem_filter.mp hv).1
      have hvne : v≠vstar:=(mem_erase.mp (mem_sdiff.mp hvR).1).1
      have hvnU : v∉UABC:=(mem_sdiff.mp hvR).2
      have hvS0 : v∈cS c3 (c6 0):=hS0_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      have hvS1 : v∈cS c3 (c6 1):=hS1_eq ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩
      have hdeg:=degI13 L hsize hlin hcov hb4 v
      have hd3 : ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=2:=by
        have hcnt : ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card =
            (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c)).card:=by
          refine card_bij (fun b hb=>(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose) ?_ ?_ ?_
          · intro b hb;have hs:=(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
            exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,hs.symm,(mem_filter.mp hb).2⟩⟩
          · intro a ha b hb heq;by_contra hne
            have h1:=(hc6_bij.2 (c3 ⟨a,(mem_filter.mp ha).1⟩)).choose_spec
            have h2:=(hc6_bij.2 (c3 ⟨b,(mem_filter.mp hb).1⟩)).choose_spec
            exact hc3 ⟨a,(mem_filter.mp ha).1⟩ ⟨b,(mem_filter.mp hb).1⟩ (fun h=>hne (congrArg Subtype.val h))
              ⟨v,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩ (h1.symm.trans ((congrArg c6 heq).trans h2))
          · intro c hc;obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
            exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hc6_inj ((hc6_bij.2 (c3 B)).choose_spec.trans hBc)⟩
        rw [hcnt]
        have heq : (univ.filter fun c : Fin 6=>v∈cS c3 (c6 c))={0,1}:=by
          ext x;simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton];constructor
          · intro hx;rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx (mem_filter.mp hv).2
            · exact absurd (mem_union_left _ (mem_union_left _ hx)) hvnU
            · exact absurd (mem_union_left _ (mem_union_right _ hx)) hvnU
            · exact absurd (mem_union_right _ hx) hvnU
          · rintro (rfl | rfl);exact hvS0;exact hvS1
        rw [heq,card_pair (by decide)]
      have hd4 : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem];intro b hb
        have hb3 : b∈L.filter fun b=>3≤ b.card:=mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩
        obtain ⟨x,hx⟩:=hc6_bij.2 (c3 ⟨b,hb3⟩)
        have hvx : v∈cS c3 (c6 x):=mcS.mpr ⟨⟨b,hb3⟩,hx.symm,(mem_filter.mp hb).2⟩
        rcases h6_cov x with rfl | rfl | rfl | rfl | rfl | rfl
        · have:=hcls_all3 (c6 0) hsz0 hw0 ⟨b,hb3⟩ hx.symm;have:=(mem_filter.mp (mem_filter.mp hb).1).2;dsimp only at *;omega
        · have:=hcls_all3 (c6 1) hsz1 hw1 ⟨b,hb3⟩ hx.symm;have:=(mem_filter.mp (mem_filter.mp hb).1).2;dsimp only at *;omega
        · exact (mem_filter.mp hv).2 hvx
        · exact hvnU (mem_union_left _ (mem_union_left _ hvx))
        · exact hvnU (mem_union_left _ (mem_union_right _ hvx))
        · exact hvnU (mem_union_right _ hvx)
      omega
    let cAct : Fin 6→ Fin 7:=fun i=>⟨i.1,by omega⟩
    let A : Fin 6→ B13:=fun i=>match i.1 with
      | 0=>insert vstar R8 | 1=>insert vstar R8 | 2=>{vstar} | 3=>{vstar} | 4=>{vstar} | _=>∅
    let need : Fin 13→ ℕ:=fun v=>if v=vstar then 5 else if v∈R8 then 2 else 0
    have hprec:=bPDFE L (cS c7) cAct (fun a b h=>Fin.ext (Fin.mk.inj h)) need A
      (fun c=>by
        fin_cases c <;> simp only [A,cAct]
        · rw [show (⟨0,by omega⟩ : Fin 7)=0 from rfl,hS7_0];refine disjoint_left.mpr fun v hv hvS=>?_
          rcases mem_insert.mp hv with rfl | h8;exact hv_not_supp _ hvS
          exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_left _ hvS))
        · rw [show (⟨1,by omega⟩ : Fin 7)=1 from rfl,hS7_1];refine disjoint_left.mpr fun v hv hvS=>?_
          rcases mem_insert.mp hv with rfl | h8;exact hv_not_supp _ hvS
          exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_right _ hvS))
        · rw [show (⟨2,by omega⟩ : Fin 7)=2 from rfl,hS7_2];exact disjoint_singleton_left.mpr (hv_not_supp _)
        · exact disjoint_singleton_left.mpr (fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h
            have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega)
        · exact disjoint_singleton_left.mpr (fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h
            have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega)
        · exact Finset.disjoint_empty_left _)
      (fun v=>by
        rw [card_filter,Fin.sum_univ_six];dsimp only [A,need]
        by_cases hv : v=vstar;· subst hv;simp
        · by_cases h8 : v∈R8 <;> simp [hv,h8])
      (fun c=>by
        let U:=univ \ cS c7 (cAct c)
        have hdyn_eq : ∀ (v : Fin 13) (c' : Fin 6),
            ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct c'))).card =
            (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c7 (cAct c'))).card:=fun v c'=>by
          congr 1;ext e;simp only [mem_filter,and_assoc]
        have hsing_enum : ∀ (sval : ℕ),1≤ sval→ vstar∈U →
            A c={vstar} →
            sval+min (univ.filter fun t' : Fin 6=>t'.1 < c.1∧vstar∉cS c7 (cAct t')).card
              (need vstar - 1 - (univ.filter fun t' : Fin 6=>c.1 < t'.1∧vstar∈A t').card) ≤
              (L.filter fun e=>e.card=2∧vstar∈e∧Disjoint e (cS c7 (cAct c))).card →
            ∃ (r : ℕ) (f : Fin r→ Fin 13),Function.Injective f∧A c=univ.image f∧
              ∀ j : Fin r,(if U.card % 2=0 then min (j.1+1) (U.card - 1) else j.1+1) +
                min (univ.filter fun t' : Fin 6=>t'.1 < c.1∧f j∉cS c7 (cAct t')).card
                  (need (f j) - 1 - (univ.filter fun t' : Fin 6=>c.1 < t'.1∧f j∈A t').card) ≤
                ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c7 (cAct c))).card:=by
          intro sval hspos hvU hAc hbd
          refine ⟨1,fun _=>vstar,fun a b _=>Subsingleton.elim a b,by rw [hAc];ext x;simp,fun j=>?_⟩
          have hj0 : j.1=0:=by omega
          have hUpos : 1≤ U.card:=card_pos.mpr ⟨vstar,hvU⟩
          dsimp only;rw [hdyn_eq,hj0];split_ifs <;> omega
        fin_cases c
        · have hS0 : cS c7 (cAct ⟨0,by decide⟩)=cS c3 (c6 cA):=hS7_0
          have hAU : A 0⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
            rw [hS0] at hvS;rcases mem_insert.mp hv with rfl | h8;exact hv_not_supp _ hvS
            exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_left _ hvS))⟩
          let sc0 (v : Fin 13) : ℕ:=if v=vstar then 8 else 5
          have hsc0 : ∀ v∈A 0,sc0 v+min (univ.filter fun t' : Fin 6=>t'.1 < 0∧v∉cS c7 (cAct t')).card
              (need v - 1 - (univ.filter fun t' : Fin 6=>0 < t'.1∧v∈A t').card) ≤
              ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct ⟨0,by decide⟩))).card:=fun v hv=>by
            rw [hdyn_eq,hS0];have h0 : (univ.filter fun t' : Fin 6=>t'.1 < 0∧v∉cS c7 (cAct t')).card=0:=by simp
            rw [h0,Nat.zero_min,add_zero];dsimp only [sc0]
            by_cases hvs : v=vstar
            · rw [hvs,if_pos rfl,havf_vstar_eq L hsize hcov vstar hvstar0 _ (hv_not_supp _),cScW6 c3 hc3];omega
            · rw [if_neg hvs]
              have h8 : v∈R8:=by rcases mem_insert.mp hv with rfl | h;exact absurd rfl hvs;exact h
              have hav:=havf_le4_of_w12_12 L hlin c3 hc3 (c6 0) (c6 1) (c6 cA) (fun h=>absurd (hc6_inj h) (by decide))
                (fun h=>hcA_ne.1 (hc6_inj h).symm) (fun h=>hcA_ne.2.1 (hc6_inj h).symm)
                hsz0 hsz1 vstar (hv_not_supp _) hS0_eq hS1_eq hwA v hvs ((mem_sdiff.mp (hAU hv)).2 |> fun h=>by rw [hS0] at h;exact h)
              have hd:=hd2_R8 v h8;split_ifs at hav <;> omega
          have hcap0 : ∀ b : ℕ,((A 0).filter fun v=>sc0 v≤ b).card≤ b:=fun b=>by
            by_cases hb4 : b≤ 4
            · have he : ((A 0).filter fun v=>sc0 v≤ b)=∅:=by ext v;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _;dsimp only [sc0];split_ifs <;> omega
              rw [he,card_empty];omega
            · have hle5 : (A 0).card≤ 5:=(card_insert_le _ _).trans (by omega)
              exact (card_le_card (filter_subset _ _)).trans (by omega)
          by_cases hUev : U.card % 2=0
          · exact (eSEe (A 0) U sc0 hAU hUev (fun b _=>hcap0 b)).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
              ⟨f,hfi,hAf,fun j=>by rw [if_pos hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc0 (f j) (hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩))⟩
          · exact (exists_staircase_enum (A 0) sc0 hcap0).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
              ⟨f,hfi,hAf,fun j=>by rw [if_neg hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc0 (f j) (hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩))⟩
        · have hS1 : cS c7 (cAct ⟨1,by decide⟩)=cS c3 (c6 cB):=hS7_1
          have hAU : A 1⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
            rw [hS1] at hvS;rcases mem_insert.mp hv with rfl | h8;exact hv_not_supp _ hvS
            exact (mem_sdiff.mp (mem_filter.mp h8).1).2 (mem_union_left _ (mem_union_right _ hvS))⟩
          let sc1 (v : Fin 13) : ℕ:=if v=vstar then 7 else 4
          have hsc1 : ∀ v∈A 1,sc1 v+min (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t')).card
              (need v - 1 - (univ.filter fun t' : Fin 6=>1 < t'.1∧v∈A t').card) ≤
              ((L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (cS c7 (cAct ⟨1,by decide⟩))).card:=fun v hv=>by
            rw [hdyn_eq,hS1]
            have hmin1 : (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t')).card≤ 1:=by
              have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 1∧v∉cS c7 (cAct t'))⊆{0}:=fun x hx=>by
                have:=(mem_filter.mp hx).2.1;exact mem_singleton.mpr (Fin.ext (by omega))
              exact (card_le_card hsub).trans (by simp)
            dsimp only [sc1]
            by_cases hvs : v=vstar
            · rw [hvs] at hmin1 ⊢;rw [if_pos rfl,havf_vstar_eq L hsize hcov vstar hvstar0 _ (hv_not_supp _),cScW6 c3 hc3];omega
            · rw [if_neg hvs]
              have h8 : v∈R8:=by rcases mem_insert.mp hv with rfl | h;exact absurd rfl hvs;exact h
              have hav:=havf_le4_of_w12_12 L hlin c3 hc3 (c6 0) (c6 1) (c6 cB) (fun h=>absurd (hc6_inj h) (by decide))
                (fun h=>hcB_ne.1 (hc6_inj h).symm) (fun h=>hcB_ne.2.1 (hc6_inj h).symm)
                hsz0 hsz1 vstar (hv_not_supp _) hS0_eq hS1_eq hwB v hvs ((mem_sdiff.mp (hAU hv)).2 |> fun h=>by rw [hS1] at h;exact h)
              have hd:=hd2_R8 v h8;split_ifs at hav <;> omega
          have hcap1 : ∀ b : ℕ,((A 1).filter fun v=>sc1 v≤ b).card≤ b:=fun b=>by
            by_cases hb3 : b≤ 3
            · have he : ((A 1).filter fun v=>sc1 v≤ b)=∅:=by ext v;simp only [mem_filter,notMem_empty,iff_false,not_and];intro _;dsimp only [sc1];split_ifs <;> omega
              rw [he,card_empty];omega
            · by_cases hb6 : b≤ 6
              · have hsub : ((A 1).filter fun v=>sc1 v≤ b)⊆R8:=fun v hv=>by
                  obtain ⟨hvA,hsc⟩:=mem_filter.mp hv;dsimp only [sc1] at hsc
                  by_cases hvs : v=vstar;· rw [if_pos hvs] at hsc;omega
                  rcases mem_insert.mp hvA with rfl | h;exact absurd rfl hvs;exact h
                exact (card_le_card hsub).trans (by omega)
              · exact (card_le_card (filter_subset _ _)).trans ((card_insert_le _ _).trans (by omega))
          by_cases hUev : U.card % 2=0
          · exact (eSEe (A 1) U sc1 hAU hUev (fun b _=>hcap1 b)).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
              ⟨f,hfi,hAf,fun j=>by rw [if_pos hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc1 (f j) (hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩))⟩
          · exact (exists_staircase_enum (A 1) sc1 hcap1).imp fun r ⟨f,hfi,hAf,hfsc⟩ =>
              ⟨f,hfi,hAf,fun j=>by rw [if_neg hUev];exact (Nat.add_le_add_right (hfsc j) _).trans (hsc1 (f j) (hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩))⟩
        · refine hsing_enum 2 (by omega) (mem_sdiff.mpr ⟨mem_univ _,by rw [show cAct ⟨2,by decide⟩=2 from rfl,hS7_2];exact hv_not_supp _⟩) rfl ?_
          dsimp only;rw [show cAct ⟨2,by decide⟩=2 from rfl,hS7_2,havf_vstar_eq L hsize hcov vstar hvstar0 _ (hv_not_supp _),cScW6 c3 hc3]
          have hle2 : (univ.filter fun t' : Fin 6=>t'.1 < 2∧vstar∉cS c7 (cAct t')).card≤ 2:=by
            have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 2∧vstar∉cS c7 (cAct t'))⊆{0,1}:=fun x hx=>by
              have:=(mem_filter.mp hx).2.1;rcases x with ⟨v,hv⟩;interval_cases v <;> simp
            exact (card_le_card hsub).trans (by decide)
          omega
        · refine hsing_enum 3 (by omega) (mem_sdiff.mpr ⟨mem_univ _,fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h;have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega⟩) rfl ?_
          dsimp only;rw [show cAct ⟨3,by decide⟩=3 from rfl,havf_vstar_eq L hsize hcov vstar hvstar0 _ (fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h;have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega),hS7_3_card]
          have hle3 : (univ.filter fun t' : Fin 6=>t'.1 < 3∧vstar∉cS c7 (cAct t')).card≤ 3:=by
            have hsub : (univ.filter fun t' : Fin 6=>t'.1 < 3∧vstar∉cS c7 (cAct t'))⊆{0,1,2}:=fun x hx=>by
              have:=(mem_filter.mp hx).2.1;rcases x with ⟨v,hv⟩;interval_cases v <;> simp
            exact (card_le_card hsub).trans (by decide)
          omega
        · refine hsing_enum 2 (by omega) (mem_sdiff.mpr ⟨mem_univ _,fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h;have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega⟩) rfl ?_
          dsimp only;rw [show cAct ⟨4,by decide⟩=4 from rfl,havf_vstar_eq L hsize hcov vstar hvstar0 _ (fun h=>by
            obtain ⟨B,_,hvB⟩:=mcS.mp h;have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>vstar∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩⟩;omega),hS7_4_card]
          have hnv : need vstar=5:=by simp [need]
          omega
        · exact ⟨0,Fin.elim0,fun a=>a.elim0,by simp [A],fun j=>j.elim0⟩)
    obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
    have hrem : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card ≤
        (L.filter fun e=>e.card=2∧v∈e).card - need v:=fun v=>by
      have hc:=hN0_cov v
      have hp : ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card +
          ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion N0).card =
          (L.filter fun e=>e.card=2∧v∈e).card:=by
        rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
      omega
    exact cKSS L hMcore 7 (by omega) c7 hc7 6 vstar
      (fun A hAc hvA=>hv_not_supp (c6 5) (hS7_6 ▸ mcS.mpr ⟨A,hAc,hvA⟩))
      (by
        have heq : (univ.filter fun v : Fin 13=>∃ A : ↑(L.filter fun b=>3≤ b.card),c7 A=6∧v∈A.1)=cS c3 (c6 5):=by
          rw [← hS7_6];ext v;simp [mcS]
        rw [heq,cScW6 c3 hc3];omega)
      N0 hN0_sub hN0_match (fun A e he=>(hN0_disjS (c7 A) e he).symm.mono_left (fun x hx=>mcS.mpr ⟨A,rfl,hx⟩))
      (hN0_empty 6 fun i=>Fin.ne_of_val_ne (by dsimp only [cAct];omega))
      (by have:=hrem vstar;dsimp only [need] at this;rw [if_pos rfl,hd2_vstar] at this;omega)
      (fun v hvs=>by
        have:=hrem v;dsimp only [need] at this;rw [if_neg hvs] at this
        by_cases h8 : v∈R8
        · rw [if_pos h8,hd2_R8 v h8] at this;omega
        · rw [if_neg h8] at this;have:=hd2_le v hvs h8;split_ifs at this <;> omega)
      (fun A hAc v hv=>by
        have hv5 : v∈cS c3 (c6 5):=hS7_6 ▸ mcS.mpr ⟨A,hAc,hv⟩
        have hvs : v≠vstar:=fun h=>hv_not_supp (c6 5) (h ▸ hv5)
        have hn8 : v∉R8:=fun h=>(mem_filter.mp h).2 hv5
        have:=hrem v;dsimp only [need] at this;rw [if_neg hvs,if_neg hn8] at this
        have:=hd2_le v hvs hn8;rw [if_pos hv5] at this;omega)
private def tcValidWs : List ℕ:=[13,12,11,10,9,8,7,6,4,3]
private def mCLP {k : ℕ} (hk : 1≤ k) (clIdx : Fin k) : Fin k ≃ Fin k where
  toFun i :=
    if h1 : i.1 < clIdx.1 then ⟨i.1,by omega⟩
    else if h2 : i.1=clIdx.1 then ⟨k - 1,by omega⟩
    else ⟨i.1 - 1,by have:=i.2;omega⟩
  invFun j :=
    if h1 : j.1 < clIdx.1 then ⟨j.1,by omega⟩
    else if h2 : j.1=k - 1 then clIdx
    else ⟨j.1+1,by have:=j.2;omega⟩
  left_inv i:=by
    apply Fin.ext;dsimp only
    by_cases h1 : i.1 < clIdx.1
    · simp only [h1,↓reduceDIte]
    · by_cases h2 : i.1=clIdx.1
      · simp only [dif_neg h1,dif_pos h2]
        have hnk : ¬ (k - 1 < clIdx.1):=by have:=clIdx.2;omega
        simp only [hnk,↓reduceDIte];exact h2.symm
      · have hgt : clIdx.1 < i.1:=by omega
        have hlt1 : ¬ (i.1 - 1 < clIdx.1):=by omega
        have hne1 : ¬ (i.1 - 1=k - 1):=by have:=i.2;omega
        simp only [dif_neg h1,dif_neg h2,hlt1,hne1,↓reduceDIte];omega
  right_inv j:=by
    apply Fin.ext;dsimp only
    by_cases h1 : j.1 < clIdx.1
    · simp only [h1,↓reduceDIte]
    · by_cases h2 : j.1=k - 1
      · simp only [dif_neg h1,dif_pos h2]
        have hnc : ¬ (clIdx.1 < clIdx.1):=Nat.lt_irrefl _
        simp only [hnc,↓reduceDIte];exact h2.symm
      · have hge : clIdx.1≤ j.1:=by omega
        have hlt1 : ¬ (j.1+1 < clIdx.1):=by omega
        have hne1 : ¬ (j.1+1=clIdx.1):=by omega
        simp only [dif_neg h1,dif_neg h2,hlt1,hne1,↓reduceDIte];omega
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
private lemma f6c (c : Fin 6) : c=0∨c=1∨c=2∨c=3∨c=4∨c=5:=by
  match c with
  | ⟨0,_⟩=>exact Or.inl rfl
  | ⟨1,_⟩=>exact Or.inr (Or.inl rfl)
  | ⟨2,_⟩=>exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
private lemma tCVS (L : Finset B13) {k : ℕ}
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hsurj : ∀ c : Fin k,1≤ cSzK f c) :
    (∀ c : Fin k,cWtK f c∈tcValidWs∧cWtK f c≤ 13∧
      cSzK f c=cWtK f c / 3∧cN4K f c=cWtK f c % 3)∧
    (∑ c : Fin k,cWtK f c / 3)=(L.filter fun b=>3≤ b.card).card∧
    (∑ c : Fin k,cWtK f c % 3)=(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  have hdisj_same : ∀ c : Fin k,∀ A B : ↑L3,f A=c→ f B=c→ A≠B→ Disjoint A.1 B.1 :=
    fun c A B hA hB hne=>disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp fun hint=>hf A B hne hint (hA.trans hB.symm))
  have hcol : ∀ c : Fin k,cWtK f c∈tcValidWs∧cWtK f c≤ 13∧
      cSzK f c=cWtK f c / 3∧cN4K f c=cWtK f c % 3:=fun c=>by
    have hn4_le2 : cN4K f c≤ 2:=by
      by_contra hgt;push Not at hgt
      have h3 : 3≤ (univ.filter fun X : ↑L3=>f X=c∧X.1.card=4).card:=hgt
      obtain ⟨s,hssub,hscard⟩:=exists_subset_card_eq h3
      obtain ⟨A,B,C,hAB,hAC,hBC,hs_eq⟩:=card_eq_three.mp hscard
      have hAm : A∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      have hBm : B∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      have hCm : C∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      replace hAm:=mem_filter.mp hAm
      replace hBm:=mem_filter.mp hBm
      replace hCm:=mem_filter.mp hCm
      exact hno34 ⟨A.1,(mem_filter.mp A.2).1,B.1,(mem_filter.mp B.2).1,C.1,(mem_filter.mp C.2).1,
        hAm.2.2,hBm.2.2,hCm.2.2,
        hdisj_same c A B hAm.2.1 hBm.2.1 hAB,
        hdisj_same c A C hAm.2.1 hCm.2.1 hAC,
        hdisj_same c B C hBm.2.1 hCm.2.1 hBC⟩
    have hn4_le_sz : cN4K f c≤ cSzK f c :=
      card_le_card fun X hX=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hX).2.1⟩
    have hwt_eq : cWtK f c=3*cSzK f c+cN4K f c:=by
      have hsplit : ∀ X∈univ.filter (fun X : ↑L3=>f X=c),
          X.1.card=3+if X.1.card=4 then 1 else 0:=fun X _=>by
        have h3:=(mem_filter.mp X.2).2;have h4:=hb4 X.1 (mem_filter.mp X.2).1;split_ifs <;> omega
      unfold cWtK cSzK cN4K
      rw [sum_congr rfl hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 3,
        sum_boole,Nat.cast_id,filter_filter]
    have hwt_le13 : cWtK f c≤ 13:=by
      rw [← cScWK f hf c]
      exact (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
    have hsz_ge1:=hsurj c
    have hsz_div : cSzK f c=cWtK f c / 3:=by omega
    have hn4_mod : cN4K f c=cWtK f c % 3:=by omega
    have hmem : cWtK f c∈tcValidWs:=by
      simp only [tcValidWs,List.mem_cons,List.not_mem_nil,or_false];omega
    exact ⟨hmem,hwt_le13,hsz_div,hn4_mod⟩
  have hsum_sz : (∑ c : Fin k,cWtK f c / 3)=L3.card:=by
    have h1 : (∑ c : Fin k,cWtK f c / 3)=∑ c : Fin k,cSzK f c :=
      sum_congr rfl fun c _=>(hcol c).2.2.1.symm
    rw [h1]
    have hfib:=card_eq_sum_card_fiberwise (s:=(univ : Finset ↑L3))
      (t:=(univ : Finset (Fin k))) (f:=f) (fun _ _=>mem_univ _)
    rw [card_univ,Fintype.card_coe] at hfib
    exact hfib.symm
  have hsum_n4 : (∑ c : Fin k,cWtK f c % 3)=(L.filter fun b=>b.card=4).card:=by
    have h1 : (∑ c : Fin k,cWtK f c % 3)=∑ c : Fin k,cN4K f c :=
      sum_congr rfl fun c _=>(hcol c).2.2.2.symm
    rw [h1]
    have hfib:=card_eq_sum_card_fiberwise
      (s:=univ.filter fun X : ↑L3=>X.1.card=4)
      (t:=(univ : Finset (Fin k))) (f:=f) (fun _ _=>mem_univ _)
    have hflt_eq : ∀ c : Fin k,
        (univ.filter fun X : ↑L3=>X.1.card=4).filter (fun X=>f X=c) =
        univ.filter fun X : ↑L3=>f X=c∧X.1.card=4:=fun c=>by
      ext X;simp [and_comm]
    have hcard_eq : (univ.filter fun X : ↑L3=>X.1.card=4).card =
        (L.filter fun b=>b.card=4).card:=by
      refine card_bij (fun X _=>X.1) ?_ ?_ ?_
      · intro X hX;exact mem_filter.mpr ⟨(mem_filter.mp X.2).1,(mem_filter.mp hX).2⟩
      · intro X _ Y _ hXY;exact Subtype.ext hXY
      · intro b hb;have h3 : 3≤ b.card:=by have:=(mem_filter.mp hb).2;omega
        exact ⟨⟨b,mem_filter.mpr ⟨(mem_filter.mp hb).1,h3⟩⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩
    rw [← hcard_eq,hfib]
    exact sum_congr rfl fun c _=>congrArg Finset.card (hflt_eq c).symm
  exact ⟨hcol,hsum_sz,hsum_n4⟩
private lemma f7c (c : Fin 7) : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6:=by
  match c with
  | ⟨0,_⟩=>exact Or.inl rfl
  | ⟨1,_⟩=>exact Or.inr (Or.inl rfl)
  | ⟨2,_⟩=>exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ⟨6,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
private lemma tc_decode_wcode {k : ℕ} (hk : k=6∨k=7) (w : Fin k→ ℕ) (code : ℕ)
    (hlt : ∀ c : Fin k,w c < 16) (hcode : (∑ c : Fin k,w c*16 ^ c.1)=code) :
    ∀ c : Fin k,w c=(code / 16 ^ c.1) % 16:=by
  rcases hk with rfl | rfl
  · rw [Fin.sum_univ_six] at hcode
    have h0:=hlt 0;have h1:=hlt 1;have h2:=hlt 2
    have h3:=hlt 3;have h4:=hlt 4;have h5:=hlt 5
    norm_num at hcode
    intro c;rcases f6c c with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num;omega)
  · rw [Fin.sum_univ_seven] at hcode
    have h0:=hlt 0;have h1:=hlt 1;have h2:=hlt 2
    have h3:=hlt 3;have h4:=hlt 4;have h5:=hlt 5;have h6:=hlt 6
    norm_num at hcode
    intro c;rcases f7c c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num;omega)
private lemma tcMoveIdx_eq_symm {k : ℕ} (hk : 1≤ k) (clIdx c : Fin k) :
    ((mCLP hk clIdx).symm c).1=tcMoveIdx k clIdx.1 c.1:=by
  dsimp only [mCLP,tcMoveIdx]
  by_cases h1 : c.1 < clIdx.1
  · have h1' : c < clIdx:=h1
    simp [Nat.blt_eq,h1,h1']
  · have h1' : ¬ (c < clIdx):=fun h=>h1 h
    by_cases h2 : c.1=k - 1
    · have hnk : ¬ (k - 1 < clIdx.1):=by have:=clIdx.2;omega
      simp [Nat.blt_eq,h1',h2,hnk]
    · simp [Nat.blt_eq,h1,h1',h2]
private lemma tcMatchStats_spec {k : ℕ} (hk : 1≤ k) (code : ℕ) (clIdx : Fin k) (L3c : ℕ)
    (szs ws n4s : ℕ→ ℕ) (h : tcMatchStats k code clIdx.1 L3c szs ws n4s=true) :
    (∑ i : Fin k,((code / 16 ^ i.1) % 16) / 3)=L3c∧
    ∀ c : Fin k,
      let w:=(code / 16 ^ ((mCLP hk clIdx).symm c).1) % 16
      w / 3=szs c.1∧w=ws c.1∧w % 3=n4s c.1:=by
  unfold tcMatchStats at h
  obtain ⟨hL,hAll⟩:=Bool.and_eq_true _ _ |>.mp h
  have hL' : (∑ i : Fin k,((code / 16 ^ i.1) % 16) / 3)=L3c:=by
    rw [← sNEq k (fun i=>((code / 16 ^ i) % 16) / 3)];exact Nat.beq_eq.mp hL
  refine ⟨hL',fun c=>?_⟩
  have hc:=List.all_eq_true.mp hAll c.1 (List.mem_range.mpr c.2)
  rw [← tcMoveIdx_eq_symm hk clIdx c] at hc
  simp only [Bool.and_eq_true,Nat.beq_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩
private theorem close_wc_k6_w12m0 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin 6)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hsurj : ∀ c : Fin 6,1≤ cSzK f c)
    (code : ℕ) (hcode : (∑ i : Fin 6,cWtK f i*16 ^ i.1)=code)
    (clIdx : Fin 6) (L3c : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hmatch : tcMatchStats 6 code clIdx.1 L3c szs ws n4s=true)
    (hchk : (Nat.beq (szs 0) 4&&Nat.beq (ws 0) 12&&Nat.beq (szs 1) 4&&Nat.beq (ws 1) 12 &&
      Nat.beq (szs 5) 1&&Nat.ble (ws 5) 4&&Nat.ble (ws 3) 4&&Nat.ble (ws 4) 4&&Nat.ble (ws 2) 8 &&
      (Nat.ble 8 (ws 2)||Nat.ble 8 (ws 2+ws 3 - szs 2*szs 3) ||
       Nat.ble 8 (ws 2+ws 3+ws 4 - szs 2*szs 3 - szs 2*szs 4 - szs 3*szs 4)))=true)
    (vmin : Fin 13)
    (hd3_min0 : ((L.filter fun b=>3≤ b.card).filter fun b=>vmin∈b).card=0) :
    False:=by
  have ⟨hcol,_,_⟩:=tCVS L hb4 hno34 f hf hsurj
  have hdec:=tc_decode_wcode (Or.inl rfl) (fun c=>cWtK f c) code
    (fun c=>by have:=(hcol c).2.1;omega) hcode
  have ⟨_,hm_all⟩:=tcMatchStats_spec (by omega) code clIdx L3c szs ws n4s hmatch
  let e:=mCLP (k:=6) (by omega) clIdx
  let f' : ↑(L.filter fun b=>3≤ b.card)→ Fin 6:=e ∘ f
  have hf' : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f' A≠f' B :=
    fun A B hAB hint heq=>hf A B hAB hint (e.injective heq)
  have hsz : ∀ c : Fin 6,cSzK f' c=szs c.1:=fun c=>by
    rw [(cSCE f e c).1,(hcol (e.symm c)).2.2.1,hdec (e.symm c)];exact (hm_all c).1
  have hwt : ∀ c : Fin 6,cWtK f' c=ws c.1:=fun c=>by
    rw [(cSCE f e c).2.1,hdec (e.symm c)];exact (hm_all c).2.1
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsz0,hw0⟩,hsz1⟩,hw1⟩,hsz5⟩,hwl4⟩,hw3⟩,hw4⟩,hw2⟩,hun_chk⟩:=hchk
  have hun8 : 8≤ (cS f' 3∪cS f' 4∪cS f' 2).card:=by
    have hS2 : (cS f' 2).card=ws 2:=(cScWK f' hf' 2).trans (hwt 2)
    have hS3 : (cS f' 3).card=ws 3:=(cScWK f' hf' 3).trans (hwt 3)
    have hS4 : (cS f' 4).card=ws 4:=(cScWK f' hf' 4).trans (hwt 4)
    have hi : ∀ a b : Fin 6,a≠b→ (cS f' a∩cS f' b).card≤ szs a.1*szs b.1:=fun a b hab=>by
      have h:=(tPR L hlin f' hf' univ a b hab 0 (Nat.zero_le _)).1
      rw [hsz a,hsz b] at h
      have heq : (univ.filter fun v=>v∈cS f' a∧v∈cS f' b)=cS f' a∩cS f' b:=by ext v;simp
      rw [heq] at h;exact h
    have hle1 : (cS f' 2).card≤ (cS f' 3∪cS f' 4∪cS f' 2).card :=
      card_le_card subset_union_right
    have hle2 : (cS f' 2∪cS f' 3).card≤ (cS f' 3∪cS f' 4∪cS f' 2).card :=
      card_le_card (union_subset subset_union_right (subset_union_left.trans subset_union_left))
    have hu23:=card_union_add_card_inter (cS f' 2) (cS f' 3)
    have hi23 : (cS f' 2∩cS f' 3).card≤ szs 2*szs 3:=hi 2 3 (by decide)
    have hi24 : (cS f' 2∩cS f' 4).card≤ szs 2*szs 4:=hi 2 4 (by decide)
    have hi34 : (cS f' 3∩cS f' 4).card≤ szs 3*szs 4:=hi 3 4 (by decide)
    have hcomm : cS f' 3∪cS f' 4∪cS f' 2=(cS f' 2∪cS f' 3)∪cS f' 4:=by
      ext v;simp [or_comm,or_left_comm]
    have hu234:=card_union_add_card_inter (cS f' 2∪cS f' 3) (cS f' 4)
    have hi_23_4 : ((cS f' 2∪cS f' 3)∩cS f' 4).card≤ szs 2*szs 4+szs 3*szs 4:=by
      rw [union_inter_distrib_right];exact (card_union_le _ _).trans (Nat.add_le_add hi24 hi34)
    rw [hcomm] at hle1 hle2 ⊢;rcases hun_chk with (h | h) | h <;> omega
  exact c6W12 L hsize hlin hcov hb4 hMcore f' hf' id Function.injective_id
    ((hsz 0).trans hsz0) ((hwt 0).trans hw0)
    ((hsz 1).trans hsz1) ((hwt 1).trans hw1)
    ((hsz 5).trans hsz5) (by dsimp only [id];rw [show cWt6 f' 5=cWtK f' 5 from rfl,hwt 5];exact hwl4)
    3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [id];rw [show cWt6 f' 3=cWtK f' 3 from rfl,hwt 3];exact hw3)
    (by dsimp only [id];rw [show cWt6 f' 4=cWtK f' 4 from rfl,hwt 4];exact hw4)
    (by dsimp only [id];rw [show cWt6 f' 2=cWtK f' 2 from rfl,hwt 2];exact hw2)
    hun8 vmin hd3_min0
end TCEng

open TCEng

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore _hgeLo _hle13 _hW12 hb4 _hn4 hno34 f wc hf hsurj _hwsq _hsort ⟨hmem, v0, hv0⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hwc | hwc | hwc | hwc
  · exact close_wc_k6_w12m0 L hsize hlin hcov hb4 hno34 hMcore f hf hsurj 3360972 hwc 3 13 (fun i => match i with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 1) (fun i => match i with | 0 => 12 | 1 => 12 | 2 => 8 | 3 => 3 | 4 => 3 | _ => 4) (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | _ => 1) (Eq.refl true) (Eq.refl true) v0 hv0
  · exact close_wc_k6_w12m0 L hsize hlin hcov hb4 hno34 hMcore f hf hsurj 3425484 hwc 5 12 (fun i => match i with | 0 => 4 | 1 => 4 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 1) (fun i => match i with | 0 => 12 | 1 => 12 | 2 => 4 | 3 => 4 | 4 => 4 | _ => 3) (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0) (Eq.refl true) (Eq.refl true) v0 hv0
  · exact close_wc_k6_w12m0 L hsize hlin hcov hb4 hno34 hMcore f hf hsurj 3426252 hwc 5 13 (fun i => match i with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 1) (fun i => match i with | 0 => 12 | 1 => 12 | 2 => 7 | 3 => 4 | 4 => 4 | _ => 3) (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0) (Eq.refl true) (Eq.refl true) v0 hv0
  · exact close_wc_k6_w12m0 L hsize hlin hcov hb4 hno34 hMcore f hf hsurj 4474572 hwc 5 13 (fun i => match i with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 1) (fun i => match i with | 0 => 12 | 1 => 12 | 2 => 6 | 3 => 4 | 4 => 4 | _ => 4) (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 1) (Eq.refl true) (Eq.refl true) v0 hv0
