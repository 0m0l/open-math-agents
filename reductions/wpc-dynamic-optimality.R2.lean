import OMAStatements.S_wpc_dynamic_optimality
import Mathlib

/-!
A static paired-tree potential formulation of dynamic optimality.

H1 is the linear-cost reset property on the product of the splay and offline
state spaces, for n at least four. On paper this follows from the linear-cost
splay transformation theorem of Levy and Tarjan (arXiv:1907.06310v3,
Theorem 3.4), ordinary rotation diameter at most 2n-2, and simulation of
each splay by its rotations. The bound is on the offline cost of the reset.

H2 is the finite system of local difference inequalities on a potential on
pairs of trees (one splay transition and one offline rotation/access at a time).
No absolute bound on that potential is required. The reset bound forces
its oscillation to be O(n), and we prove the full run inequality by
telescoping. In the reverse direction, the supremum of possible future
cost excess constructs a feasible local potential from any global bound.
We also check totality of splayCost and handle n below four outright.
-/

namespace OMA.R_wpc_dynamic_optimality_R2
open OMA.S_wpc_dynamic_optimality

private theorem search_exists_aux {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (k : Fin n)
    (hord : t.inorder.Pairwise (·<·)) (hk : k∈t.inorder) (fr : List (Frame (Fin n))) :
    ∃ h, search k t fr=some h := by
  induction t generalizing fr with
  | empty => simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hk
  | node l x r ihl ihr =>
    simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder,List.pairwise_append,List.pairwise_cons] at hord
    simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder,List.mem_append,List.mem_cons] at hk
    rcases hk with hl | he | hr
    · have hlt : k<x := hord.2.2 k hl x (by simp)
      rw [search,compare_lt_iff_lt.mpr hlt]
      exact ihl hord.1 hl _
    · subst x
      simp [search]
    · have hgt : x<k := hord.2.1.1 k hr
      rw [search,compare_gt_iff_gt.mpr hgt]
      exact ihr hord.2.1.2 hr _

private theorem search_exists {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (ht : IsBST t) (k : Fin n) :
    ∃ h, search k t []=some h := by
  apply search_exists_aux
  · rw [ht,List.pairwise_iff_getElem]
    intro i j hi hj h
    rw [List.getElem_finRange,List.getElem_finRange]
    change i < j
    exact h
  · rw [ht]
    exact List.mem_finRange k

private theorem search_inorder {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (k : Fin n)
    (fr : List (Frame (Fin n))) (h : SearchHit (Fin n)) (he : search k t fr = some h) :
    h.ancestors.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) (h.left.inorder ++ h.key :: h.right.inorder) =
    fr.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) t.inorder := by
  induction t generalizing fr with
  | empty => simp [search] at he
  | node l x r ihl ihr =>
    rw [search] at he
    split at he
    · simpa [OMA.S_wpc_dynamic_optimality.Tree.inorder] using ihl _ he
    · simp only [Option.some.injEq] at he
      subst h
      rfl
    · simpa [OMA.S_wpc_dynamic_optimality.Tree.inorder] using ihr _ he

private theorem splay_inorder {n : ℕ} (k : Fin n) (l r : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (fr : List (Frame (Fin n))) :
    (splayUp k l r fr).inorder =
    fr.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) (l.inorder ++ k :: r.inorder) := by
  induction fr using List.twoStepInduction generalizing l r with
  | nil => rfl
  | singleton f => cases f <;> simp [splayUp,OMA.S_wpc_dynamic_optimality.Tree.inorder,List.append_assoc]
  | cons_cons f g rest ih _ =>
    cases f <;> cases g <;> simp [splayUp,ih,OMA.S_wpc_dynamic_optimality.Tree.inorder,List.append_assoc]

private theorem splay_bst {n : ℕ} {t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)} {k : Fin n} {h : SearchHit (Fin n)}
    (ht : IsBST t) (he : search k t []=some h) : IsBST (splayUp h.key h.left h.right h.ancestors) := by
  unfold IsBST
  rw [splay_inorder,search_inorder t k [] h he]
  exact ht

private theorem rotation_bst {n : ℕ} {t u : OMA.S_wpc_dynamic_optimality.Tree (Fin n)} (hr : Rotation t u)
    (ht : IsBST t) : IsBST u := by
  have he : u.inorder=t.inorder := by
    clear ht
    induction hr <;> simp_all [OMA.S_wpc_dynamic_optimality.Tree.inorder,List.append_assoc]
  exact he.trans ht

private theorem search_len {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (k : Fin n)
    (fr : List (Frame (Fin n))) (h : SearchHit (Fin n)) (he : search k t fr=some h) :
    h.ancestors.length ≤ fr.length+t.inorder.length := by
  induction t generalizing fr with
  | empty => simp [search] at he
  | node l x r ihl ihr =>
    rw [search] at he
    split at he
    · have hh := ihl _ he
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at *
      omega
    · simp only [Option.some.injEq] at he
      subst h
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder]
    · have hh := ihr _ he
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at *
      omega

private theorem total_cost {n : ℕ} (requests : List (Fin n)) (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (ht : IsBST t) : ∃ c, splayCost requests t=some c ∧ c≤(1+2*n)*requests.length := by
  induction requests generalizing t with
  | nil => exact ⟨0,rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨h,he⟩ := search_exists t ht k
    obtain ⟨c,hc,hbound⟩ := ih _ (splay_bst ht he)
    have hl := search_len t k [] h he
    rw [ht,List.length_finRange] at hl
    simp only [List.length_nil,zero_add] at hl
    refine ⟨1+2*h.ancestors.length+c,?_,?_⟩
    · simp [splayCost,he,hc]
    · simp only [List.length_cons]
      nlinarith

private theorem offline_lower {n : ℕ} {t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)} {requests : List (Fin n)} {c : ℕ}
    (h : OfflineRun t requests c) : requests.length≤c := by
  induction h <;> (try simp only [List.length_nil,List.length_cons]) <;> omega

private theorem run_bound {n : ℕ} (C : ℕ)
    (P : OMA.S_wpc_dynamic_optimality.Tree (Fin n) → OMA.S_wpc_dynamic_optimality.Tree (Fin n) → ℤ)
    (hrot : ∀ s o o', IsBST s → IsBST o → IsBST o' → Rotation o o' →
      P s o'-P s o≤(C:ℤ))
    (hacc : ∀ s o k hs ho, IsBST s → IsBST o →
      search k s []=some hs → search k o []=some ho →
      1+2*(hs.ancestors.length:ℤ)+P (splayUp hs.key hs.left hs.right hs.ancestors) o-P s o
        ≤ (C:ℤ)*(1+(ho.ancestors.length:ℤ)))
    {o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)} {requests : List (Fin n)} {b : ℕ}
    (hr : OfflineRun o requests b) (s : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (hs : IsBST s) (ho : IsBST o) :
    ∃ c s' o', splayCost requests s=some c ∧ IsBST s' ∧ IsBST o' ∧
       (c:ℤ) ≤ (C:ℤ)*b+P s o-P s' o' := by
  induction hr generalizing s with
  | done tree =>
    exact ⟨0,s,tree,rfl,hs,ho,by simp⟩
  | @rotate tree next requests cost rot run ih =>
    have hnext := rotation_bst rot ho
    obtain ⟨c,s',o',hc,hs',ho',hbd⟩ := ih s hs hnext
    refine ⟨c,s',o',hc,hs',ho',?_⟩
    have hstep := hrot s tree next hs ho hnext rot
    push_cast
    linarith
  | @access tree target hit requests cost hsearch run ih =>
    obtain ⟨h,he⟩ := search_exists s hs target
    have hnext := splay_bst hs he
    obtain ⟨c,s',o',hc,hs',ho',hbd⟩ := ih (splayUp h.key h.left h.right h.ancestors) hnext ho
    refine ⟨1+2*h.ancestors.length+c,s',o',?_,hs',ho',?_⟩
    · simp [splayCost,he,hc]
    · have hstep := hacc s tree target h hit hs ho he hsearch
      push_cast
      linarith

private theorem telescope (C : ℕ) (p : ℕ → ℤ) (b : ℕ → ℕ) (m : ℕ)
    (h : ∀ i < m, p (i+1)-p i ≤ (C:ℤ)*b i) :
    p m-p 0 ≤ (C:ℤ)*(∑ i ∈ Finset.range m,b i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Finset.sum_range_succ,Nat.cast_add,mul_add]
    linarith

private theorem potential_necessity {n : ℕ} (C D : ℕ)
    (hBound : ∀ (s o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (req : List (Fin n)) (c b : ℕ),
      IsBST s → IsBST o → splayCost req s=some c → OfflineRun o req b → c≤C*b+D*n) :
    ∃ P : OMA.S_wpc_dynamic_optimality.Tree (Fin n) → OMA.S_wpc_dynamic_optimality.Tree (Fin n) → ℤ,
      (∀ s o o', IsBST s → IsBST o → IsBST o' → Rotation o o' → P s o'-P s o≤(C:ℤ)) ∧
      (∀ s o k hs ho, IsBST s → IsBST o →
        search k s []=some hs → search k o []=some ho →
        1+2*(hs.ancestors.length:ℤ)+P (splayUp hs.key hs.left hs.right hs.ancestors) o-P s o
          ≤ (C:ℤ)*(1+(ho.ancestors.length:ℤ))) := by
  let A (s o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) : Set ℤ :=
    {z | ∃ (req : List (Fin n)) (c b : ℕ), splayCost req s=some c ∧
      OfflineRun o req b ∧ z=(c:ℤ)-(C:ℤ)*b}
  let P (s o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) := sSup (A s o)
  have hbdd (s o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (hs : IsBST s) (ho : IsBST o) :
      BddAbove (A s o) := by
    refine ⟨(D:ℤ)*n,?_⟩
    rintro z ⟨req,c,b,hc,hb,rfl⟩
    have h := hBound s o req c b hs ho hc hb
    have hi : (c:ℤ) ≤ (C:ℤ)*b+(D:ℤ)*n := by exact_mod_cast h
    change (c:ℤ)-(C:ℤ)*b ≤ (D:ℤ)*n
    linarith
  have hne (s o : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) : (A s o).Nonempty :=
    ⟨0,[],0,0,rfl,OfflineRun.done o,by simp⟩
  refine ⟨P,?_,?_⟩
  · intro s o o' hs ho ho' hr
    have hle : P s o' ≤ P s o+(C:ℤ) := by
      apply csSup_le (hne s o')
      intro z hz
      obtain ⟨req,c,b,hc,hb,he⟩ := hz
      have hw : z-(C:ℤ) ∈ A s o := by
        refine ⟨req,c,1+b,hc,OfflineRun.rotate hr hb,?_⟩
        rw [he]
        push_cast
        ring
      have hx := le_csSup (hbdd s o hs ho) hw
      change z-(C:ℤ)≤P s o at hx
      linarith
    linarith
  · intro s o k hsHit hoHit hs ho hsearchS hsearchO
    let s' := splayUp hsHit.key hsHit.left hsHit.right hsHit.ancestors
    let a : ℤ := 1+2*(hsHit.ancestors.length:ℤ)
    let b : ℤ := 1+(hoHit.ancestors.length:ℤ)
    change a+P s' o-P s o ≤ (C:ℤ)*b
    have hle : P s' o ≤ P s o+(C:ℤ)*b-a := by
      apply csSup_le (hne s' o)
      intro z hz
      obtain ⟨req,c,d,hc,hd,he⟩ := hz
      have hw : z+a-(C:ℤ)*b ∈ A s o := by
        refine ⟨k::req,1+2*hsHit.ancestors.length+c,1+hoHit.ancestors.length+d,?_,
          OfflineRun.access hsearchO hd,?_⟩
        · have hc' : splayCost req (splayUp hsHit.key hsHit.left hsHit.right hsHit.ancestors) = some c := hc
          simp [splayCost,hsearchS,hc']
        · rw [he]
          dsimp [a,b]
          push_cast
          ring
      have hx := le_csSup (hbdd s o hs ho) hw
      change z+a-(C:ℤ)*b≤P s o at hx
      linarith
    linarith

def H1 : Prop :=
    ∃ B : ℕ, ∀ n : ℕ, 4 ≤ n →
      ∀ s o s' o' : OMA.S_wpc_dynamic_optimality.Tree (Fin n),
      IsBST s → IsBST o → IsBST s' → IsBST o' →
      ∃ (m : ℕ) (S O : ℕ → OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (b : ℕ → ℕ),
        S 0=s ∧ O 0=o ∧ S m=s' ∧ O m=o' ∧
        (∀ i ≤ m, IsBST (S i) ∧ IsBST (O i)) ∧
        (∀ i < m,
          (S (i+1)=S i ∧ Rotation (O i) (O (i+1)) ∧ b i=1) ∨
          (∃ (k : Fin n) (hs ho : SearchHit (Fin n)),
            search k (S i) []=some hs ∧ search k (O i) []=some ho ∧
            S (i+1)=splayUp hs.key hs.left hs.right hs.ancestors ∧
            O (i+1)=O i ∧ b i=1+ho.ancestors.length)) ∧
        (∑ i ∈ Finset.range m,b i)≤B*n

def H2 : Prop :=
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ P : OMA.S_wpc_dynamic_optimality.Tree (Fin n) → OMA.S_wpc_dynamic_optimality.Tree (Fin n) → ℤ,
      (∀ s o o', IsBST s → IsBST o → IsBST o' → Rotation o o' → P s o'-P s o≤(C:ℤ)) ∧
      (∀ s o k hs ho, IsBST s → IsBST o →
        search k s []=some hs → search k o []=some ho →
        1+2*(hs.ancestors.length:ℤ)+P (splayUp hs.key hs.left hs.right hs.ancestors) o-P s o
          ≤ (C:ℤ)*(1+(ho.ancestors.length:ℤ)))

theorem main : H1 → H2 → type_of% @OMA.S_wpc_dynamic_optimality.main := by
  intro h1 h2
  obtain ⟨B,hB⟩ := h1
  obtain ⟨C,hC,hP⟩ := h2
  refine ⟨max C 7,C*B,by omega,?_⟩
  intro n s req hs
  obtain ⟨c,hc,hlen⟩ := total_cost req s hs
  refine ⟨c,hc,?_⟩
  intro o b ho hrun
  by_cases hn : 4 ≤ n
  · obtain ⟨P,hrot,hacc⟩ := hP n hn
    obtain ⟨c',s',o',hc',hs',ho',hbd⟩ := run_bound C P hrot hacc hrun s hs ho
    rw [hc] at hc'
    obtain rfl : c = c' := Option.some.inj hc'
    obtain ⟨m,S,O,bs,hS0,hO0,hSm,hOm,hvalid,htrace,hcost⟩ :=
      hB n hn s' o' s o hs' ho' hs ho
    have hstep : ∀ i < m, P (S (i+1)) (O (i+1))-P (S i) (O i) ≤ (C:ℤ)*bs i := by
      intro i hi
      have hv := hvalid i (by omega)
      have hv' := hvalid (i+1) (by omega)
      rcases htrace i hi with ⟨hS,hrot',hb⟩ | ⟨k,ha,hb,he,he',hS,hO,hB⟩
      · rw [hS,hb,Nat.cast_one,mul_one]
        exact hrot _ _ _ hv.1 hv.2 hv'.2 hrot'
      · rw [hS,hO,hB]
        have hh := hacc _ _ k ha hb hv.1 hv.2 he he'
        push_cast
        linarith
    have hpot := telescope C (fun i => P (S i) (O i)) bs m hstep
    rw [hS0,hO0,hSm,hOm] at hpot
    push_cast at hpot
    have hcast : ((∑ i ∈ Finset.range m,bs i):ℤ) ≤ (B:ℤ)*n := by exact_mod_cast hcost
    have hh := mul_le_mul_of_nonneg_left hcast (show (0:ℤ)≤C by positivity)
    have hfin : (c:ℤ) ≤ (C:ℤ)*b+(C:ℤ)*B*n := by nlinarith [hbd,hpot,hh]
    have hfin' : c ≤ C*b+C*B*n := by exact_mod_cast hfin
    exact hfin'.trans (Nat.add_le_add_right (Nat.mul_le_mul_right b (le_max_left _ _)) _)
  · have h1 : 1+2*n≤7 := by omega
    have h2 := offline_lower hrun
    calc
      c ≤ (1+2*n)*req.length := hlen
      _ ≤ 7*b := Nat.mul_le_mul h1 h2
      _ ≤ max C 7*b+C*B*n := by
        have hh := Nat.mul_le_mul_right b (le_max_right C 7)
        omega

end OMA.R_wpc_dynamic_optimality_R2
