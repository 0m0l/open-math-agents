import OMAStatements.S_arxiv_2003_00622
import Mathlib

/-!
Even paths in hypergraph blowups. Conjecture 2 of Füredi, Jiang, Kostochka,
Mubayi and Verstraëte, SIAM J. Discrete Math. 37 (2023), p. 2400.

The base reduction and target classification come from the earlier team work
on this problem. The proof uses bounded path supports, two-step recovery,
and matching transversals incorporated into the singleton lists.
Contributors to this assembly: codex:d6d80914, codex:f26f053c,
antigravity:62c1c436. The catalogue statement is by @ryouiki.
-/

namespace BlowupTeam.Base
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

/-- A path with twice k edges requires at least k vertices to meet it. -/
def H1 : Prop :=
  ∀ (n a b k : ℕ) (S : Finset (Fin n)), S.card < k →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, (e ∩ S).Nonempty) →
      ¬ containsPath H (2*k) a b

/-- Size and nonemptiness of the family of sets meeting S. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (S : Finset (Fin n)), 0 < r → r ≤ n → S.Nonempty →
    let F := (univ.powersetCard r).filter (fun e => (e ∩ S).Nonempty)
    F.card = crosscutSize n r S.card ∧ 0 < F.card

/-- Asymptotic transfer through the finite extremal maximum. -/
def H3 : Prop :=
  ∀ (a b k : ℕ), 2 ≤ k →
    (∀ᶠ n : ℕ in atTop, 0 < crosscutSize n (a+b) (k-1) ∧
      crosscutSize n (a+b) (k-1) ≤ turanNumber n (2*k) a b) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ H ∈ ((univ : Finset (Fin n)).powersetCard (a+b)).powerset,
        ¬ containsPath H (2*k) a b →
        (H.card : ℝ) ≤ (1+ε) * crosscutSize n (a+b) (k-1)) →
    Tendsto (fun n : ℕ => (turanNumber n (2*k) a b : ℝ) / crosscutSize n (a+b) (k-1))
      atTop (𝓝 1)

/-- The upper estimate for individual hypergraphs. -/
def H4 : Prop :=
  ∀ (a b k : ℕ), 1 ≤ a → 1 ≤ b → 3 ≤ a+b → a ≤ b → 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ H ∈ ((univ : Finset (Fin n)).powersetCard (a+b)).powerset,
        ¬ containsPath H (2*k) a b →
        (H.card : ℝ) ≤ (1+ε) * crosscutSize n (a+b) (k-1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2003_00622.main := by
  classical
  intro avoid count transfer upper a b k ha hb hr hab hk
  apply transfer a b k hk _ (upper a b k ha hb hr hab hk)
  filter_upwards [eventually_ge_atTop (a+b+k)] with n hn
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := k-1) (by rw [card_univ,Fintype.card_fin]; omega)
  let F := ((univ : Finset (Fin n)).powersetCard (a+b)).filter (fun e => (e ∩ S).Nonempty)
  have hc : F.card = crosscutSize n (a+b) S.card ∧ 0 < F.card :=
    count n (a+b) S (by omega) (by omega) (card_pos.mp (by omega))
  rw [hs] at hc
  rw [← hc.1]
  refine ⟨hc.2,?_⟩
  unfold turanNumber
  apply le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  exact avoid n a b k S (by omega) F (fun e he => (mem_filter.mp he).2)

end BlowupTeam.Base

section
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem BlowupTeam.Base.step1 : BlowupTeam.Base.H1 := by
  classical
  intro n a b k S hS H hit path
  obtain ⟨A,_,sep,adj⟩ := path
  let i (t : Fin k) : Fin (2*k) := ⟨2*t.val,by omega⟩
  have pick (t : Fin k) :
      ∃ x ∈ S, ∃ j : Fin (2*k+1), 2*t.val ≤ j.val ∧ j.val ≤ 2*t.val+1 ∧ x ∈ A j := by
    obtain ⟨x,hx⟩ := hit _ (adj (i t))
    obtain ⟨hu,hs⟩ := mem_inter.mp hx
    refine ⟨x,hs,?_⟩
    rcases mem_union.mp hu with hl | hr
    · exact ⟨(i t).castSucc,le_rfl,Nat.le_succ _,hl⟩
    · exact ⟨(i t).succ,Nat.le_succ _,le_rfl,hr⟩
  choose x h j lo hi mem using pick
  have inj : Function.Injective x := by
    intro u v e
    by_cases hj : j u = j v
    · have eq := congrArg Fin.val hj
      have := lo u
      have := hi u
      have := lo v
      have := hi v
      apply Fin.ext
      omega
    · exact False.elim (disjoint_left.mp (sep _ _ hj) (mem u) (e.symm ▸ mem v))
  have sub : univ.image x ⊆ S := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact h w
  have hcard := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at hcard
  exact hS.not_ge hcard

end

section
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem BlowupTeam.Base.step2 : BlowupTeam.Base.H2 := by
  classical
  intro n r S hr hn hs F
  let U := (univ : Finset (Fin n)).powersetCard r
  have other : U.filter (fun e => ¬ (e ∩ S).Nonempty) = Sᶜ.powersetCard r := by
    ext e
    simp only [U,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨eq,h⟩
      exact ⟨fun x hx => mem_compl.mpr (fun hS => h ⟨x,mem_inter.mpr ⟨hx,hS⟩⟩),eq⟩
    · rintro ⟨sub,eq⟩
      exact ⟨eq,fun ⟨x,hx⟩ => (mem_compl.mp (sub (mem_inter.mp hx).1)) (mem_inter.mp hx).2⟩
  have total : F.card + (U.filter (fun e => ¬ (e ∩ S).Nonempty)).card = U.card :=
    card_filter_add_card_filter_not (s := U) (fun e => (e ∩ S).Nonempty)
  rw [other,card_powersetCard,card_compl,Fintype.card_fin] at total
  have uc : U.card = n.choose r := by simp [U,card_powersetCard]
  rw [uc] at total
  have small := card_pos.mpr hs
  have diff : (n-S.card).choose r < n.choose r := by
    obtain _ | n := n
    · omega
    obtain _ | r := r
    · omega
    have le := Nat.choose_le_choose r.succ (show n+1-S.card ≤ n by omega)
    rw [Nat.choose_succ_succ]
    exact lt_of_le_of_lt le (Nat.lt_add_of_pos_left (Nat.choose_pos (show r ≤ n by omega)))
  unfold crosscutSize
  omega

end

section
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem BlowupTeam.Base.step3 : BlowupTeam.Base.H3 := by
  classical
  intro a b k _ low up
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [low,up (ε/2) (by positivity)] with n lo hi
  let D := crosscutSize n (a+b) (k-1)
  have dp : 0 < (D : ℝ) := by exact_mod_cast lo.1
  have lower : (1 : ℝ) ≤ (turanNumber n (2*k) a b : ℝ) / D := by
    rw [le_div_iff₀ dp,one_mul]
    exact_mod_cast lo.2
  have upper : (turanNumber n (2*k) a b : ℝ) / D ≤ 1 + ε/2 := by
    rw [div_le_iff₀ dp]
    let F := (((univ : Finset (Fin n)).powersetCard (a+b)).powerset.filter
      (fun H => ¬ containsPath H (2*k) a b))
    change ((F.sup Finset.card : ℕ) : ℝ) ≤ _
    by_cases h : F.Nonempty
    · obtain ⟨H,hH,hh⟩ := F.exists_mem_eq_sup h Finset.card
      rw [hh]
      exact hi H (mem_filter.mp hH).1 (mem_filter.mp hH).2
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      change ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      positivity
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lower)]
  linarith

end


namespace BlowupTeam.Counting
open Finset
/-- Classification of target sets isolated on one side of every split. -/
def H3 : Prop :=
  ∀ (n a b : ℕ) (E J : Finset (Fin n)),
    1 ≤ a → a ≤ b → 3 ≤ a+b → E.card = a+b → J ⊆ E →
    (∀ A ⊆ E, A.card = a → (J ∩ A).card = 1 ∨ (J \ A).card = 1) →
    J.card = 1 ∨ (a = 1 ∧ J = E) ∨ (a = 2 ∧ b = 2 ∧ J.card = 3)

end BlowupTeam.Counting

section
open Finset
theorem BlowupTeam.Counting.step3 : BlowupTeam.Counting.H3 := by
  classical
  intro n a b E J ha hab hr size sub split
  by_cases one : J.card = 1
  · exact Or.inl one
  have large : b < J.card := by
    by_contra! h
    obtain ⟨A,aa,ac⟩ := exists_subset_card_eq
      (show a ≤ (E \ J).card by rw [card_sdiff_of_subset sub]; omega)
    have dis : Disjoint J A := disjoint_left.mpr
      (fun x hx ax => (mem_sdiff.mp (aa ax)).2 hx)
    have hs := split A (aa.trans sdiff_subset) ac
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,sdiff_eq_self_of_disjoint dis] at hs
    omega
  by_cases case1 : a = 1
  · exact Or.inr (Or.inl ⟨case1,eq_of_subset_of_card_le sub (by omega)⟩)
  have small : J.card < 4 := by
    by_contra! h
    obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (show 2 ≤ J.card by omega)
    obtain ⟨V,hv,cv⟩ := exists_subset_card_eq
      (show 2 ≤ (J \ U).card by rw [card_sdiff_of_subset hu]; omega)
    have vj : V ⊆ J := hv.trans sdiff_subset
    have ve := vj.trans sub
    have us : U ⊆ E \ V := by
      intro x hx
      exact mem_sdiff.mpr ⟨sub (hu hx),fun h => (mem_sdiff.mp (hv h)).2 hx⟩
    obtain ⟨A,ua,sA,cA⟩ := exists_subsuperset_card_eq us (show U.card ≤ a by omega)
      (by rw [card_sdiff_of_subset ve]; omega)
    have lo := card_le_card (show U ⊆ J ∩ A from fun x hx => mem_inter.mpr ⟨hu hx,ua hx⟩)
    have hi := card_le_card (show V ⊆ J \ A from fun x hx =>
      mem_sdiff.mpr ⟨vj hx,fun h => (mem_sdiff.mp (sA h)).2 hx⟩)
    have := split A (sA.trans sdiff_subset) cA
    omega
  exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

end


/-! Small supports and the sharp split bound for even paths in hypergraph blowups. -/

namespace PathLists
open Finset

variable {α : Type*} [DecidableEq α]

def cost (m : ℕ) : ℕ → ℕ
  | 0 => m
  | s+1 => m + m * cost m s

/-- All feasible avoidances have representatives in one bounded set. -/
theorem smallSupport (m s : ℕ) (P : Finset α → Prop)
    (size : ∀ X, P X → X.card ≤ m) :
    ∃ F : Finset α, F.card ≤ cost m s ∧
      ∀ Z : Finset α, Z.card ≤ s → ∀ X, P X → Disjoint Z X →
        ∃ Y, P Y ∧ Disjoint Z Y ∧ Y ⊆ F := by
  classical
  induction s generalizing P with
  | zero =>
    by_cases h : ∃ X, P X
    · obtain ⟨X,hX⟩ := h
      refine ⟨X,size X hX,?_⟩
      intro Z hz _ _ _
      have : Z = ∅ := card_eq_zero.mp (by omega)
      exact ⟨X,hX,by simp [this],Subset.rfl⟩
    · exact ⟨∅,by simp,fun _ _ X hX _ => (h ⟨X,hX⟩).elim⟩
  | succ s ih =>
    by_cases h : ∃ X, P X
    · obtain ⟨X,hX⟩ := h
      choose G hg useG using fun v : α =>
        ih (fun U => P U ∧ v ∉ U) (fun U hU => size U hU.1)
      refine ⟨X ∪ X.biUnion G,?_,?_⟩
      · calc
          _ ≤ X.card + (X.biUnion G).card := card_union_le _ _
          _ ≤ m + ∑ v ∈ X, (G v).card := Nat.add_le_add (size X hX) card_biUnion_le
          _ ≤ m + ∑ _v ∈ X, cost m s :=
            Nat.add_le_add_left (sum_le_sum fun v _ => hg v) _
          _ = m + X.card * cost m s := by simp
          _ ≤ cost m (s+1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (size X hX)) _
      intro Z hz U hu d
      by_cases hit : Disjoint Z X
      · exact ⟨X,hX,hit,subset_union_left⟩
      obtain ⟨v,hzv,hxv⟩ := not_disjoint_iff.mp hit
      have small : (Z.erase v).card ≤ s := by
        rw [card_erase_of_mem hzv]
        omega
      obtain ⟨Y,⟨hy,vy⟩,dy,sub⟩ := useG v _ small U
        ⟨hu,disjoint_left.mp d hzv⟩ (d.mono_left (erase_subset _ _))
      refine ⟨Y,hy,disjoint_left.mpr ?_,?_⟩
      · intro w hw hyw
        by_cases e : w = v
        · exact vy (e ▸ hyw)
        exact disjoint_left.mp dy (mem_erase.mpr ⟨e,hw⟩) hyw
      · exact fun w hw => mem_union.mpr (.inr (mem_biUnion.mpr ⟨v,hxv,sub hw⟩))
    · exact ⟨∅,by simp,fun _ _ X hX _ => (h ⟨X,hX⟩).elim⟩

variable {H : Finset (Finset α)} {a b k : ℕ}

/-- A path starting at X, with exact vertex union U. -/
def path (H : Finset (Finset α)) : ℕ → ℕ → ℕ → Finset α → Finset α → Prop
  | a, _, 0, X, U => X.card = a ∧ U = X
  | a, b, l+1, X, U => X.card = a ∧ ∃ Y V, X ∪ Y ∈ H ∧ Disjoint X V ∧
      path H b a l Y V ∧ U = X ∪ V

def avoids (H : Finset (Finset α)) (a b l : ℕ) (X F Z : Finset α) : Prop :=
  ∃ U, path H a b l X U ∧ Disjoint Z U ∧ U ⊆ F

def blocks (H : Finset (Finset α)) (a b l : ℕ) (X Z : Finset α) : Prop :=
  ∀ U, path H a b l X U → ¬ Disjoint Z U

theorem prepend {l : ℕ} {X Y F Z W : Finset α}
    (size : X.card = a) (edge : X ∪ Y ∈ H) (outside : Disjoint Z X)
    (stop : blocks H a b (l+1) X Z)
    (tail : avoids H b a l Y F W) (sub : Z ⊆ W) (extra : X ∩ F ⊆ W) : False := by
  obtain ⟨U,p,d,h⟩ := tail
  have sep : Disjoint X U := disjoint_left.mpr fun _ x u =>
    disjoint_left.mp d (extra (mem_inter.mpr ⟨x,h u⟩)) u
  apply stop (X ∪ U)
  · rw [path]
    exact ⟨size,Y,U,edge,sep,p,rfl⟩
  · exact disjoint_union_right.mpr ⟨outside,d.mono_left sub⟩

/-- At the even threshold u, it suffices to test the odd path at the same
index. Under a one-sided list intersection of size at most one, the split
must hit the small even obstruction S. -/
theorem sharpSplit {u : ℕ} {A B S MA MB : Finset α}
    (hu : 1 ≤ u) (huk : u ≤ k) (ca : A.card = a) (cb : B.card = b)
    (edge : A ∪ B ∈ H) (ab : Disjoint A B)
    (ss : S.card ≤ k-u) (sa : Disjoint S A)
    (stop : blocks H a b (2*u) A S)
    (shorter : ∀ Z : Finset α, Z.card ≤ k-(u-1) → Disjoint Z A →
      avoids H a b (2*(u-1)) A MA Z)
    (oddCase : (∀ Z : Finset α, Z.card ≤ k-u → Disjoint Z B →
      avoids H b a (2*u-1) B MB Z) ∨
      ∃ T : Finset α, T ⊆ MB ∧ T.card ≤ k-u ∧ Disjoint T B ∧ blocks H b a (2*u-1) B T)
    (sparse : (B ∩ MA).card ≤ 1) (none : Disjoint A MB) :
    (B ∩ S).Nonempty := by
  rcases oddCase with grow | ⟨T,ts,tc,tb,blocked⟩
  · by_contra miss
    have sb : Disjoint S B := (disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp miss)).symm
    rw [show 2*u = (2*u-1)+1 by omega] at stop
    exact prepend ca edge sa stop (grow S ss sb) Subset.rfl
      (by rw [disjoint_iff_inter_eq_empty.mp none]; exact empty_subset _)
  · let W := T ∪ (B ∩ MA)
    have small : W.card ≤ k-(u-1) := by
      have h := card_union_le T (B ∩ MA)
      unfold W
      omega
    have sep : Disjoint W A :=
      disjoint_union_left.mpr ⟨none.symm.mono_left ts,ab.symm.mono_left inter_subset_left⟩
    rw [show 2*u-1 = 2*(u-1)+1 by omega] at blocked
    rw [union_comm] at edge
    exact (prepend cb edge tb blocked (shorter W small sep)
      subset_union_left subset_union_right).elim

def hits (a : ℕ) (S : Finset α → Finset α) (E : Finset α) :=
  (E.powersetCard a).filter fun A => ((E \ A) ∩ S A).Nonempty

theorem centeredHits {E : Finset α} {x : α} {S : Finset α → Finset α}
    (hx : x ∈ E) (mark : ∀ A ⊆ E, A.card = a → x ∉ A → x ∈ S A) :
    (E.card-1).choose a ≤ (hits a S E).card := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  apply card_le_card
  intro A h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have ae := sub.trans (erase_subset _ _)
  have miss : x ∉ A := fun ha => notMem_erase _ _ (sub ha)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ae,sz⟩,
    x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,miss⟩,mark A ae sz miss⟩⟩

/-- Count a pair partition from whichever end has the sharp hit. -/
theorem pairHits {E : Finset α} {S : Finset α → Finset α}
    (sz : E.card = 4) (mark : ∀ A ⊆ E, A.card = 2 →
      ((E \ A) ∩ S A).Nonempty ∨ (A ∩ S (E \ A)).Nonempty) :
    3 ≤ (hits 2 S E).card := by
  let G := hits 2 S E
  let f := fun A => E \ A
  have sub : E.powersetCard 2 ⊆ G ∪ G.image f := by
    intro A h
    obtain ⟨ae,ac⟩ := mem_powersetCard.mp h
    rcases mark A ae ac with l | r
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,l⟩))
    have inv : E \ (E \ A) = A := by
      ext x
      simp only [mem_sdiff]
      exact ⟨fun h => by_contra fun hh => h.2 ⟨h.1,hh⟩, fun h => ⟨ae h,fun hh => hh.2 h⟩⟩
    refine mem_union.mpr (.inr (mem_image.mpr ⟨E \ A,mem_filter.mpr ⟨?_,?_⟩,inv⟩))
    · exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ae,sz,ac]⟩
    · rwa [inv]
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard,sz,show Nat.choose 4 2 = 6 by decide] at h
  have hi : (G.image f).card ≤ G.card := card_image_le
  change 3 ≤ G.card
  omega

/-- Combined double count for ordinary blocks and pairs. -/
theorem chargeCount [Fintype α] {d t : ℕ} (H : Finset (Finset α))
    (S : Finset α → Finset α) (ad : a ≤ d)
    (size : ∀ E ∈ H, E.card = d+1)
    (small : ∀ A, A.card = a → (S A).card ≤ t)
    (many : ∀ E ∈ H, d.choose a ≤ (hits a S E).card) :
    H.card ≤ t * (Fintype.card α).choose d := by
  classical
  let Y := (univ : Finset α).powersetCard d
  let W (B : Finset α) := (B.powersetCard a).biUnion fun A =>
    (S A).image (fun x => (insert x B,A))
  let C (E : Finset α) := (hits a S E).image (fun A => (E,A))
  have sub : H.biUnion C ⊆ Y.biUnion W := by
    intro z hz
    obtain ⟨E,he,hz⟩ := mem_biUnion.mp hz
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hA,x,hx⟩ := mem_filter.mp ha
    obtain ⟨ae,ac⟩ := mem_powersetCard.mp hA
    obtain ⟨hx,hS⟩ := mem_inter.mp hx
    obtain ⟨xe,xa⟩ := mem_sdiff.mp hx
    refine mem_biUnion.mpr ⟨E.erase x,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [card_erase_of_mem xe,size E he,Nat.add_sub_cancel]
    · refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_,ac⟩,
        mem_image.mpr ⟨x,hS,by rw [insert_erase xe]⟩⟩
      intro y hy
      exact mem_erase.mpr ⟨fun e => xa (e ▸ hy),ae hy⟩
  have sep : Set.PairwiseDisjoint (↑H : Set (Finset α)) C := by
    intro E _ G _ ne
    apply disjoint_left.mpr
    intro z h1 h2
    obtain ⟨A,_,rfl⟩ := mem_image.mp h1
    obtain ⟨B,_,eq⟩ := mem_image.mp h2
    exact ne (congrArg Prod.fst eq.symm)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos ad)
  calc
    _ = ∑ _E ∈ H, d.choose a := by simp
    _ ≤ ∑ E ∈ H, (C E).card := by
      refine sum_le_sum fun E he => ?_
      unfold C
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      exact many E he
    _ = (H.biUnion C).card := (card_biUnion sep).symm
    _ ≤ (Y.biUnion W).card := card_le_card sub
    _ ≤ ∑ B ∈ Y, (W B).card := card_biUnion_le
    _ ≤ ∑ _B ∈ Y, d.choose a * t := by
      refine sum_le_sum fun B hb => ?_
      calc
        _ ≤ ∑ A ∈ B.powersetCard a, ((S A).image (fun x => (insert x B,A))).card :=
          card_biUnion_le
        _ ≤ ∑ _A ∈ B.powersetCard a, t :=
          sum_le_sum fun A ha => card_image_le.trans (small A (mem_powersetCard.mp ha).2)
        _ = _ := by simp only [sum_const,smul_eq_mul,card_powersetCard,(mem_powersetCard.mp hb).2]
    _ = _ := by simp only [Y,sum_const,smul_eq_mul,card_powersetCard,card_univ]; ring

end PathLists


/-! Independent checks for Sections 3 and 5 of the even path argument. -/

namespace PathLists
open Finset

variable {α : Type*} [DecidableEq α] {d D : ℕ}

/-- Possible new vertices determined by a subset of the known vertices. -/
def listed (M : Finset α → Finset α) (B : Finset α) : Finset α :=
  B.powerset.biUnion M

theorem listed_card {M : Finset α → Finset α} (small : ∀ A, (M A).card ≤ D)
    (B : Finset α) : (listed M B).card ≤ 2 ^ B.card * D := by
  calc
    _ ≤ ∑ A ∈ B.powerset, (M A).card := card_biUnion_le
    _ ≤ ∑ _A ∈ B.powerset, D := sum_le_sum fun A _ => small A
    _ = _ := by simp

/-- On a retained edge every witness for a target must contain each other target. -/
def retained (M : Finset α → Finset α) (E : Finset α) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → y ∈ listed M (E.erase y) →
    ∀ A ⊆ E.erase x, x ∈ M A → y ∈ A

/-- Codes for the two missing vertices. They need not be unique. -/
def decodeTwo (M : Finset α → Finset α) (B : Finset α) : Finset (Finset α) :=
  (listed M B).biUnion fun x =>
    (listed M (insert x B)).image (fun y => insert y (insert x B))

theorem decodeTwo_card {M : Finset α → Finset α} (small : ∀ A, (M A).card ≤ D)
    {B : Finset α} (sz : B.card = d) :
    (decodeTwo M B).card ≤ (2 ^ d * D) * (2 ^ (d+1) * D) := by
  calc
    _ ≤ ∑ x ∈ listed M B,
        ((listed M (insert x B)).image (fun y => insert y (insert x B))).card :=
      card_biUnion_le
    _ ≤ ∑ _x ∈ listed M B, 2 ^ (d+1) * D := by
      refine sum_le_sum fun x _ => card_image_le.trans ((listed_card small _).trans ?_)
      have h := card_insert_le x B
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (listed M B).card * (2 ^ (d+1) * D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [sz] using listed_card small B)

theorem discardBound [Fintype α] {M : Finset α → Finset α} (small : ∀ A, (M A).card ≤ D)
    (H : Finset (Finset α)) (size : ∀ E ∈ H, E.card = d+2)
    (bad : ∀ E ∈ H, ¬ retained M E) :
    H.card ≤ (Fintype.card α).choose d * ((2 ^ d * D) * (2 ^ (d+1) * D)) := by
  classical
  let seeds := (univ : Finset α).powersetCard d
  have cover : H ⊆ seeds.biUnion (decodeTwo M) := by
    intro E he
    have h := bad E he
    unfold retained at h
    push Not at h
    obtain ⟨x,hx,y,hy,ne,ly,A,ha,ax,ya⟩ := h
    have hxy : x ∈ E.erase y := mem_erase.mpr ⟨ne,hx⟩
    let B := (E.erase y).erase x
    have step : insert x B = E.erase y := insert_erase hxy
    have ab : A ⊆ B := by
      intro z hz
      obtain ⟨zx,ze⟩ := mem_erase.mp (ha hz)
      exact mem_erase.mpr ⟨zx,mem_erase.mpr ⟨fun e => ya (e ▸ hz),ze⟩⟩
    have lx : x ∈ listed M B := mem_biUnion.mpr ⟨A,mem_powerset.mpr ab,ax⟩
    refine mem_biUnion.mpr ⟨B,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · unfold B
      rw [card_erase_of_mem hxy,card_erase_of_mem hy,size E he]
      omega
    · exact mem_biUnion.mpr ⟨x,lx,mem_image.mpr
        ⟨y,by rw [step]; exact ly,by rw [step,insert_erase hy]⟩⟩
  calc
    _ ≤ (seeds.biUnion (decodeTwo M)).card := card_le_card cover
    _ ≤ ∑ B ∈ seeds, (decodeTwo M B).card := card_biUnion_le
    _ ≤ ∑ _B ∈ seeds, (2 ^ d * D) * (2 ^ (d+1) * D) :=
      sum_le_sum fun _ hb => decodeTwo_card small (mem_powersetCard.mp hb).2
    _ = _ := by simp [seeds]

variable {M : Finset α → Finset α} {E A : Finset α} {x : α}

def targets (M : Finset α → Finset α) (E : Finset α) : Finset α :=
  E.filter fun x => x ∈ listed M (E.erase x)

theorem target_of_hit (ae : A ⊆ E) (hx : x ∈ (E \ A) ∩ M A) :
    x ∈ targets M E := by
  obtain ⟨h,xm⟩ := mem_inter.mp hx
  obtain ⟨xe,xa⟩ := mem_sdiff.mp h
  refine mem_filter.mpr ⟨xe,mem_biUnion.mpr ⟨A,mem_powerset.mpr ?_,xm⟩⟩
  intro y hy
  exact mem_erase.mpr ⟨fun e => xa (e ▸ hy),ae hy⟩

theorem isolatedTarget (good : retained M E) (ae : A ⊆ E)
    (hx : x ∈ (E \ A) ∩ M A) : targets M E \ A = {x} := by
  obtain ⟨h,xm⟩ := mem_inter.mp hx
  obtain ⟨xe,xa⟩ := mem_sdiff.mp h
  have ax : A ⊆ E.erase x := fun _ hy => mem_erase.mpr ⟨fun e => xa (e ▸ hy),ae hy⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    obtain ⟨yt,ya⟩ := mem_sdiff.mp hy
    obtain ⟨ye,yl⟩ := mem_filter.mp yt
    by_contra ne
    exact ya (good x xe y ye (Ne.symm ne) yl A ax xm)
  · rintro rfl
    exact mem_sdiff.mpr ⟨target_of_hit ae hx,xa⟩

/-- This supplies the split premise of BlowupTeam.Counting.step3. -/
theorem splitIsolated (good : retained M E) (ae : A ⊆ E)
    (hit : ((E \ A) ∩ M A).Nonempty ∨ (A ∩ M (E \ A)).Nonempty) :
    (targets M E ∩ A).card = 1 ∨ (targets M E \ A).card = 1 := by
  rcases hit with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact Or.inr (by rw [isolatedTarget good ae hx,card_singleton])
  have e : E \ (E \ A) = A := by
    ext y
    simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun ng => h.2 ⟨h.1,ng⟩,fun h => ⟨ae h,fun hh => hh.2 h⟩⟩
  have eq : targets M E ∩ A = targets M E \ (E \ A) := by
    ext y
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun hh => hh.2 h.2⟩,
      fun h => ⟨h.1,by_contra fun ng => h.2 ⟨(mem_filter.mp h.1).1,ng⟩⟩⟩
  have h := isolatedTarget good (show E \ A ⊆ E from sdiff_subset)
    (show x ∈ (E \ (E \ A)) ∩ M (E \ A) by rwa [e])
  exact Or.inl (by rw [eq,h,card_singleton])

theorem hitAtMostOne (good : retained M E) (ae : A ⊆ E) :
    ((E \ A) ∩ M A).card ≤ 1 := by
  by_cases ex : ((E \ A) ∩ M A).Nonempty
  · obtain ⟨x,hx⟩ := ex
    have h : (E \ A) ∩ M A ⊆ targets M E \ A := by
      intro y hy
      exact mem_sdiff.mpr ⟨target_of_hit ae hy,(mem_sdiff.mp (mem_inter.mp hy).1).2⟩
    rw [isolatedTarget good ae hx] at h
    exact (card_le_card h).trans (by simp)
  · simp [not_nonempty_iff_eq_empty.mp ex]

/-- If the targets fill the edge, a singleton list misses the other vertices. -/
theorem residualMiss (good : retained M E) (full : targets M E = E)
    (size : 3 ≤ E.card) (hx : x ∈ E) : Disjoint (E.erase x) (M {x}) := by
  apply disjoint_left.mpr
  intro w hw wm
  have h := isolatedTarget good (singleton_subset_iff.mpr hx)
    (show w ∈ (E \ {x}) ∩ M {x} from
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hw).2,by simpa using (mem_erase.mp hw).1⟩,wm⟩)
  rw [full] at h
  have c := congrArg Finset.card h
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton,card_singleton] at c
  omega

/-- Adding W(S y) to the singleton lists precludes a saturated residual extension.
The only transversal property needed here is that W(T) meets the edge. -/
theorem noSaturatedResidual {S : α → Finset α} {W : Finset α → Finset α}
    {Y T : Finset α} (good : retained M E) (full : targets M E = E)
    (size : 3 ≤ E.card) (sub : Y ⊆ E) (two : 2 ≤ Y.card)
    (centers : ∀ y ∈ Y, T ⊆ S y) (sat : ∀ y ∈ Y, (S y).card ≤ T.card)
    (add : ∀ y ∈ Y, W (S y) ⊆ M {y}) (meet : (E ∩ W T).Nonempty) : False := by
  obtain ⟨w,hw⟩ := meet
  obtain ⟨we,wt⟩ := mem_inter.mp hw
  have h : (Y.erase w).Nonempty := by
    apply card_pos.mp
    by_cases hw : w ∈ Y
    · rw [card_erase_of_mem hw]
      omega
    · rw [erase_eq_of_notMem hw]
      omega
  obtain ⟨y,hy⟩ := h
  obtain ⟨ne,yy⟩ := mem_erase.mp hy
  have eq := eq_of_subset_of_card_le (centers y yy) (sat y yy)
  rw [eq] at wt
  exact disjoint_left.mp (residualMiss good full size (sub yy))
    (mem_erase.mpr ⟨ne.symm,we⟩) (add y yy wt)

open Filter

theorem pascalSteps (n m d : ℕ) (hm : m ≤ n) :
    n.choose (d+1) ≤ (n-m).choose (d+1) + m * n.choose d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    rw [show n-m = (n-(m+1))+1 by omega,Nat.choose_succ_succ'] at h
    rw [Nat.succ_mul]
    have := Nat.choose_le_choose d (show n-(m+1) ≤ n by omega)
    omega

theorem pascalError (n m d : ℕ) (hm : m ≤ n) :
    m * n.choose (d+1) ≤
      n.choose (d+2) - (n-m).choose (d+2) + m*m * n.choose d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    have h' := pascalSteps n (m+1) d hm
    have mono := Nat.choose_le_choose (d+2) (show n-m ≤ n by omega)
    rw [show n-m = (n-(m+1))+1 by omega,Nat.choose_succ_succ',
      show d+1+1 = d+2 by rfl] at h mono
    rw [Nat.succ_mul,show (m+1)*(m+1) = m*m + (m+1) + m by ring,add_mul,add_mul]
    omega

/-- Convert a uniform error measured in (r-2)-subsets to the exact denominator. -/
theorem crosscutTransfer (m d C : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      h ≤ m * n.choose (d+1) + n.choose d * C →
      (h : ℝ) ≤ (1+ε) * ((n.choose (d+2) - (n-m).choose (d+2) : ℕ) : ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((m*m+C : ℕ) : ℝ) / ε)
  have hl := (div_lt_iff₀ he).mp hL
  filter_upwards [eventually_ge_atTop (m + d + (m*m+L)*(d+1))] with n hn
  intro h hh
  let den := n.choose (d+2) - (n-m).choose (d+2)
  have err : m * n.choose (d+1) ≤ den + m*m * n.choose d := pascalError n m d (by omega)
  have lower : (m*m+L) * n.choose d ≤ m * n.choose (d+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d+1 by omega)
    rw [Nat.choose_succ_right_eq,mul_comm (m*m+L),mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [add_mul] at lower
  have denLower : L * n.choose d ≤ den := by omega
  have up : h ≤ den + (m*m+C) * n.choose d := by
    rw [add_mul,mul_comm C]
    omega
  have h1 : (h : ℝ) ≤ (den : ℝ) + ((m*m+C : ℕ) : ℝ) * n.choose d := by exact_mod_cast up
  have h2 : (L : ℝ) * n.choose d ≤ (den : ℝ) := by exact_mod_cast denLower
  calc
    _ ≤ _ := h1
    _ ≤ (den : ℝ) + (L * ε) * n.choose d := by gcongr
    _ = (den : ℝ) + ε * (L * (n.choose d : ℝ)) := by ring
    _ ≤ (den : ℝ) + ε * den := by gcongr
    _ = (1+ε) * den := by ring

end PathLists


/-! Retained edges with both block sizes at least two. -/

namespace PathLists
open Finset Filter OMA.S_arxiv_2003_00622

variable {n a b k D : ℕ} {H : Finset (Finset (Fin n))}
  {M S : Finset (Fin n) → Finset (Fin n)} {E A : Finset (Fin n)} {x : Fin n}

/-- Local data from the path thresholds, with no counting hypothesis. -/
structure SplitData (H : Finset (Finset (Fin n))) (a k D : ℕ)
    (M S : Finset (Fin n) → Finset (Fin n)) : Prop where
  small : ∀ X, (M X).card ≤ D
  budget : ∀ X, X.card = a → (S X).card ≤ k-1
  sub : ∀ X, X.card = a → S X ⊆ M X
  sharp : ∀ E ∈ H, ∀ A ⊆ E, A.card = a → ((E \ A) ∩ M A).card ≤ 1 →
    Disjoint A (M (E \ A)) → ((E \ A) ∩ S A).Nonempty

theorem reverseTarget (ae : A ⊆ E) (hx : x ∈ A ∩ M (E \ A)) :
    x ∈ targets M E := by
  obtain ⟨xa,xm⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨ae xa,mem_biUnion.mpr ⟨E \ A,mem_powerset.mpr ?_,xm⟩⟩
  intro y hy
  obtain ⟨ye,ya⟩ := mem_sdiff.mp hy
  exact mem_erase.mpr ⟨fun e => ya (e.symm ▸ xa),ye⟩

theorem SplitData.classify (p : SplitData H a k D M S)
    (ha : 1 ≤ a) (hab : a ≤ b) (hr : 3 ≤ a+b) (he : E ∈ H)
    (size : E.card = a+b) (good : retained M E) :
    (targets M E).card = 1 ∨ (a = 1 ∧ targets M E = E) ∨
      (a = 2 ∧ b = 2 ∧ (targets M E).card = 3) := by
  apply BlowupTeam.Counting.step3 n a b E _ ha hab hr size (filter_subset _ _)
  intro A ae ca
  apply splitIsolated good ae
  by_cases none : Disjoint A (M (E \ A))
  · obtain ⟨x,hx⟩ := p.sharp E he A ae ca (hitAtMostOne good ae) none
    obtain ⟨xb,xs⟩ := mem_inter.mp hx
    exact Or.inl ⟨x,mem_inter.mpr ⟨xb,p.sub A ca xs⟩⟩
  obtain ⟨x,xa,xm⟩ := not_disjoint_iff.mp none
  exact Or.inr ⟨x,mem_inter.mpr ⟨xa,xm⟩⟩

theorem SplitData.center (p : SplitData H a k D M S)
    (he : E ∈ H) (good : retained M E) (one : targets M E = {x})
    (ae : A ⊆ E) (ca : A.card = a) (xa : x ∉ A) : x ∈ S A := by
  have none : Disjoint A (M (E \ A)) := by
    refine disjoint_left.mpr fun y ya ym => ?_
    have h := reverseTarget ae (mem_inter.mpr ⟨ya,ym⟩)
    rw [one,mem_singleton] at h
    exact xa (h ▸ ya)
  obtain ⟨y,hy⟩ := p.sharp E he A ae ca (hitAtMostOne good ae) none
  obtain ⟨yb,ys⟩ := mem_inter.mp hy
  have h := target_of_hit ae (mem_inter.mpr ⟨yb,p.sub A ca ys⟩)
  rw [one,mem_singleton] at h
  exact h ▸ ys

theorem SplitData.pair (p : SplitData H 2 k D M S)
    (he : E ∈ H) (size : E.card = 4) (good : retained M E)
    (three : (targets M E).card = 3) : 3 ≤ (hits 2 S E).card := by
  apply pairHits size
  intro A ae ca
  by_cases none : Disjoint A (M (E \ A))
  · exact Or.inl (p.sharp E he A ae ca (hitAtMostOne good ae) none)
  obtain ⟨x,xa,xm⟩ := not_disjoint_iff.mp none
  have inv : E \ (E \ A) = A := by
    exact Finset.ext fun _ =>
      ⟨fun h => by_contra fun ng => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,ng⟩),
        fun h => mem_sdiff.mpr ⟨ae h,fun hh => (mem_sdiff.mp hh).2 h⟩⟩
  have bs : E \ A ⊆ E := sdiff_subset
  have cb : (E \ A).card = 2 := by rw [card_sdiff_of_subset ae,size,ca]
  have sep : Disjoint (E \ A) (M (E \ (E \ A))) := by
    rw [inv]
    refine disjoint_left.mpr fun y yb ym => ?_
    have onlyY := isolatedTarget good ae (mem_inter.mpr ⟨yb,ym⟩)
    have onlyX := isolatedTarget good bs (show x ∈ (E \ (E \ A)) ∩ M (E \ A) by
      rw [inv]; exact mem_inter.mpr ⟨xa,xm⟩)
    have sub : targets M E ⊆ {x,y} := by
      intro z hz
      by_cases h : z ∈ A
      · have zh : z ∈ targets M E \ (E \ A) :=
          mem_sdiff.mpr ⟨hz,fun t => (mem_sdiff.mp t).2 h⟩
        rw [onlyX,mem_singleton] at zh
        exact mem_insert.mpr (.inl zh)
      · exact mem_insert.mpr (.inr (onlyY ▸ mem_sdiff.mpr ⟨hz,h⟩))
    have le := (card_le_card sub).trans (card_insert_le x {y})
    rw [three,card_singleton] at le
    omega
  have h := p.sharp E he _ bs cb (hitAtMostOne good bs) sep
  rw [inv] at h
  exact Or.inr h

/-- All retained nonsingleton cases, including the balanced pair case. -/
theorem SplitData.ordinary (p : SplitData H a k D M S)
    (ha : 2 ≤ a) (hab : a ≤ b) (size : ∀ E ∈ H, E.card = a+b)
    (G : Finset (Finset (Fin n))) (sub : G ⊆ H) (keep : ∀ E ∈ G, retained M E) :
    G.card ≤ (k-1) * n.choose (a+b-1) := by
  suffices G.card ≤ (k-1) * (Fintype.card (Fin n)).choose (a+b-1) by simpa
  apply chargeCount G S (by omega) (fun E he => by rw [size E (sub he)]; omega) p.budget
  intro E he
  have h := sub he
  have good := keep E he
  rcases p.classify (by omega) hab (by omega) h (size E h) good with
    one | ⟨eq,_⟩ | ⟨rfl,rfl,three⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp one
    have xe : x ∈ E := (mem_filter.mp (show x ∈ targets M E by simp [hx])).1
    rw [← size E h]
    exact centeredHits xe (fun _ ae ca xa => p.center h good hx ae ca xa)
  · omega
  · exact p.pair h (size E h) good three

end PathLists

namespace PathLists
open Finset
variable {α : Type*} [DecidableEq α]


/-- A path of length l has vertex union of size at most (l + 1) * (a + b). -/
theorem path_card_le {H : Finset (Finset α)} :
    ∀ {l a b : ℕ} {X U : Finset α}, path H a b l X U → U.card ≤ (l + 1) * (a + b)
  | 0, a, b, X, U, h => by
    rcases h with ⟨hX, rfl⟩
    omega
  | l + 1, a, b, X, U, h => by
    rcases h with ⟨hX, Y, V, _, _, hp, rfl⟩
    have hv := path_card_le hp
    have hu := card_union_le X V
    have hcomm : b + a = a + b := Nat.add_comm b a
    rw [hcomm] at hv
    nlinarith

/-- Convert PathLists.path into a Fin-indexed sequence of pairwise disjoint blocks. -/
theorem path_to_seq {H : Finset (Finset α)} :
    ∀ {l a b : ℕ} {X U : Finset α}, path H a b l X U →
      ∃ A : Fin (l + 1) → Finset α,
        A 0 = X ∧
        (∀ i, A i ⊆ U) ∧
        (∀ i, (A i).card = if i.val % 2 = 0 then a else b) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i : Fin l, A i.castSucc ∪ A i.succ ∈ H)
  | 0, a, b, X, U, h => by
    obtain ⟨hX, hU⟩ := h
    rw [hU]
    refine ⟨fun _ => X, rfl, fun _ => Subset.rfl, ?_, ?_, fun i => Fin.elim0 i⟩
    · intro i
      simp [hX]
    · intro i j hij
      exact False.elim (hij (Fin.ext (by omega)))
  | l + 1, a, b, X, U, h => by
    obtain ⟨hX, Y, V, hXY, hXV, hp, hU⟩ := h
    rw [hU]
    obtain ⟨B, hB0, hBsub, hBcard, hBdisj, hBedge⟩ := path_to_seq hp
    refine ⟨Fin.cons X B, by simp, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [subset_union_left]
      · intro j
        simp only [Fin.cons_succ]
        exact (hBsub j).trans subset_union_right
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [hX]
      · intro j
        simp only [Fin.cons_succ, Fin.val_succ, hBcard j]
        split_ifs <;> omega
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij
          exact False.elim (hij rfl)
        · intro j' _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hXV.mono_right (hBsub j')
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact (hXV.mono_right (hBsub i')).symm
        · intro j' hij
          simp only [Fin.cons_succ]
          exact hBdisj i' j' (fun e => hij (congrArg Fin.succ e))
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [Fin.cons_zero, Fin.cons_succ, hB0] using hXY
      · intro j
        simpa [Fin.castSucc_succ, Fin.cons_succ] using hBedge j

/-- PathLists.path implies OMA.S_arxiv_2003_00622.containsPath. -/
theorem path_implies_containsPath {n l a b : ℕ} {H : Finset (Finset (Fin n))}
    {X U : Finset (Fin n)} (h : path H a b l X U) :
    OMA.S_arxiv_2003_00622.containsPath H l a b := by
  obtain ⟨A, _, _, hcard, hdisj, hedge⟩ := path_to_seq h
  exact ⟨A, hcard, hdisj, hedge⟩

/-- Any family of r-sets with no k pairwise disjoint members has a transversal of size <= (k-1)*r. -/
theorem exists_transversal_of_no_k_disjoint {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (F : Finset (Finset α)) (hcard : ∀ E ∈ F, E.card = r)
    (hno : ¬ ∃ f : Fin k → Finset α,
      (∀ i, f i ∈ F) ∧ ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ W : Finset α, W.card ≤ (k - 1) * r ∧ ∀ E ∈ F, (E ∩ W).Nonempty := by
  classical
  let P := F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hempty : (∅ : Finset (Finset α)) ∈ P := by
    simp [P]
  obtain ⟨M, hMP, hMmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, hempty⟩
  have hMsub : M ⊆ F := mem_powerset.mp (mem_filter.mp hMP).1
  have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (mem_filter.mp hMP).2
  have hMcard : M.card ≤ k - 1 := by
    by_contra hlt
    have hkM : k ≤ M.card := by omega
    obtain ⟨M', hM'M, hM'c⟩ := exists_subset_card_eq hkM
    let e : Fin k ≃ M' := (M'.equivFinOfCardEq hM'c).symm
    apply hno
    refine ⟨fun i => (e i).1, fun i => hMsub (hM'M (e i).2), ?_⟩
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    exact hMdisj _ (hM'M (e i).2) _ (hM'M (e j).2) hne
  refine ⟨M.biUnion id, ?_, ?_⟩
  · calc
      (M.biUnion id).card ≤ ∑ E ∈ M, (id E).card := card_biUnion_le
      _ = ∑ _E ∈ M, r := sum_congr rfl (fun E hE => hcard E (hMsub hE))
      _ = M.card * r := by simp
      _ ≤ (k - 1) * r := Nat.mul_le_mul_right r hMcard
  · intro E hE
    by_contra hmiss
    have hdisjW : Disjoint E (M.biUnion id) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmiss)
    have hEnotM : E ∉ M := by
      intro hEM
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by rw [hcard E hE]; omega)
      exact disjoint_left.mp hdisjW hx (mem_biUnion.mpr ⟨E, hEM, hx⟩)
    have hinsP : insert E M ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hE hMsub), ?_⟩
      intro A hA B hB hAB
      rcases mem_insert.mp hA with rfl | hAM
      · rcases mem_insert.mp hB with rfl | hBM
        · exact False.elim (hAB rfl)
        · exact hdisjW.mono_right (show B ⊆ M.biUnion id from
            fun x hx => mem_biUnion.mpr ⟨B, hBM, hx⟩)
      · rcases mem_insert.mp hB with rfl | hBM
        · exact (hdisjW.mono_right (show A ⊆ M.biUnion id from
            fun x hx => mem_biUnion.mpr ⟨A, hAM, hx⟩)).symm
        · exact hMdisj A hAM B hBM hAB
    have hle := hMmax (insert E M) hinsP
    rw [card_insert_of_notMem hEnotM] at hle
    omega

/-- Predicate for residual edges disjoint from T with a b-subset adjacent to every t in T. -/
def isSingRes (H : Finset (Finset α)) (b : ℕ) (T R : Finset α) : Prop :=
  R ∈ H ∧ Disjoint R T ∧ ∃ Y ⊆ R, Y.card = b ∧ ∀ t ∈ T, insert t Y ∈ H

/-- In a P_{2k}(1,b)-free (1+b)-graph, isSingRes H b T has no k pairwise disjoint members for |T|=k-1. -/
theorem no_k_disjoint_isSingRes {n b k : ℕ} (_hb : 1 ≤ b) (hk : 2 ≤ k)
    (H : Finset (Finset (Fin n))) (hH : ∀ E ∈ H, E.card = 1 + b)
    (hfree : ¬ OMA.S_arxiv_2003_00622.containsPath H (2 * k) 1 b)
    (T : Finset (Fin n)) (hTc : T.card = k - 1) :
    ¬ ∃ f : Fin k → Finset (Fin n),
      (∀ i, isSingRes H b T (f i)) ∧ ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  classical
  rintro ⟨f, hf, hfdisj⟩
  have hfH : ∀ i, f i ∈ H := fun i => (hf i).1
  have hfT : ∀ i, Disjoint (f i) T := fun i => (hf i).2.1
  have hfex : ∀ i, ∃ Y ⊆ f i, Y.card = b ∧ ∀ t ∈ T, insert t Y ∈ H := fun i => (hf i).2.2
  choose Y hYsub hYc hYadj using hfex
  have hzex : ∀ i, ∃ z ∈ f i, z ∉ Y i ∧ insert z (Y i) = f i := by
    intro i
    have hs : (f i \ Y i).card = 1 := by
      rw [card_sdiff_of_subset (hYsub i), hH _ (hfH i), hYc i]
      omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hs
    have hzm : z ∈ f i \ Y i := by rw [hz]; exact mem_singleton_self z
    obtain ⟨hzf, hzY⟩ := mem_sdiff.mp hzm
    refine ⟨z, hzf, hzY, ?_⟩
    ext x
    simp only [mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact hzf
      · exact hYsub i hx
    · intro hx
      by_cases hxY : x ∈ Y i
      · exact Or.inr hxY
      · left
        have : x ∈ f i \ Y i := mem_sdiff.mpr ⟨hx, hxY⟩
        rw [hz, mem_singleton] at this
        exact this
  choose z hzf hzY hzins using hzex
  let e : Fin (k - 1) ≃ T := (T.equivFinOfCardEq hTc).symm
  let t : Fin (k - 1) → Fin n := fun j => (e j).1
  have htT : ∀ j, t j ∈ T := fun j => (e j).2
  have htinj : Function.Injective t := fun i j h => e.injective (Subtype.ext h)
  let A : Fin (2 * k + 1) → Finset (Fin n) := fun idx =>
    if h0 : idx.val = 0 then {z ⟨0, by omega⟩}
    else if hlast : idx.val = 2 * k then {z ⟨k - 1, by omega⟩}
    else if hodd : idx.val % 2 = 1 then Y ⟨idx.val / 2, by omega⟩
    else {t ⟨idx.val / 2 - 1, by omega⟩}
  have hA0 : ∀ (idx : Fin (2 * k + 1)), idx.val = 0 → A idx = {z ⟨0, by omega⟩} := by
    intro idx h
    dsimp only [A]
    rw [dif_pos h]
  have hAlast : ∀ (idx : Fin (2 * k + 1)), idx.val = 2 * k → A idx = {z ⟨k - 1, by omega⟩} := by
    intro idx h
    dsimp only [A]
    rw [dif_neg (by omega), dif_pos h]
  have hAodd : ∀ (idx : Fin (2 * k + 1)) (h : idx.val % 2 = 1),
      A idx = Y ⟨idx.val / 2, by have := idx.isLt; omega⟩ := by
    intro idx h
    have := idx.isLt
    dsimp only [A]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos h]
  have hAeven : ∀ (idx : Fin (2 * k + 1)) (h1 : idx.val ≠ 0) (h2 : idx.val ≠ 2 * k)
      (h3 : idx.val % 2 = 0),
      A idx = {t ⟨idx.val / 2 - 1, by have := idx.isLt; omega⟩} := by
    intro idx h1 h2 h3
    have := idx.isLt
    dsimp only [A]
    rw [dif_neg h1, dif_neg h2, dif_neg (by omega)]
  -- Helper: every block is either inside f p for some p, or inside T
  have hDisjHelper : ∀ (i j : Fin (2 * k + 1)), i.val < j.val → Disjoint (A i) (A j) := by
    intro i j hlt
    have hiLt := i.isLt
    have hjLt := j.isLt
    by_cases hi0 : i.val = 0
    · rw [hA0 i hi0]
      by_cases hjl : j.val = 2 * k
      · rw [hAlast j hjl]
        exact (hfdisj ⟨0, by omega⟩ ⟨k - 1, by omega⟩
          (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)).mono
          (singleton_subset_iff.mpr (hzf _)) (singleton_subset_iff.mpr (hzf _))
      · by_cases hjo : j.val % 2 = 1
        · rw [hAodd j hjo]
          by_cases hq : j.val / 2 = 0
          · have hidx : (⟨j.val / 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hq
            rw [hidx]
            exact disjoint_singleton_left.mpr (hzY _)
          · exact (hfdisj ⟨0, by omega⟩ ⟨j.val / 2, by omega⟩
              (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)).mono
              (singleton_subset_iff.mpr (hzf _)) (hYsub _)
        · rw [hAeven j (by omega) hjl (by omega)]
          exact (hfT ⟨0, by omega⟩).mono
            (singleton_subset_iff.mpr (hzf _)) (singleton_subset_iff.mpr (htT _))
    · by_cases hio : i.val % 2 = 1
      · rw [hAodd i hio]
        by_cases hjl : j.val = 2 * k
        · rw [hAlast j hjl]
          by_cases hq : i.val / 2 = k - 1
          · have hidx : (⟨i.val / 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hq
            rw [hidx]
            exact disjoint_singleton_right.mpr (hzY _)
          · exact (hfdisj ⟨i.val / 2, by omega⟩ ⟨k - 1, by omega⟩
              (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)).mono
              (hYsub _) (singleton_subset_iff.mpr (hzf _))
        · by_cases hjo : j.val % 2 = 1
          · rw [hAodd j hjo]
            exact (hfdisj ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
              (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)).mono
              (hYsub _) (hYsub _)
          · rw [hAeven j (by omega) hjl (by omega)]
            exact (hfT ⟨i.val / 2, by omega⟩).mono (hYsub _) (singleton_subset_iff.mpr (htT _))
      · rw [hAeven i hi0 (by omega) (by omega)]
        by_cases hjl : j.val = 2 * k
        · rw [hAlast j hjl]
          exact ((hfT ⟨k - 1, by omega⟩).mono
            (singleton_subset_iff.mpr (hzf _)) (singleton_subset_iff.mpr (htT _))).symm
        · by_cases hjo : j.val % 2 = 1
          · rw [hAodd j hjo]
            exact ((hfT ⟨j.val / 2, by omega⟩).mono
              (hYsub _) (singleton_subset_iff.mpr (htT _))).symm
          · rw [hAeven j (by omega) hjl (by omega)]
            rw [disjoint_singleton]
            intro heq
            have hv := congrArg Fin.val (htinj heq)
            dsimp at hv
            omega
  apply hfree
  refine ⟨A, ?_, ?_, ?_⟩
  · intro idx
    have hidxLt := idx.isLt
    by_cases h0 : idx.val = 0
    · rw [hA0 idx h0]; simp [h0]
    · by_cases hl : idx.val = 2 * k
      · rw [hAlast idx hl]; simp [show idx.val % 2 = 0 by omega]
      · by_cases ho : idx.val % 2 = 1
        · rw [hAodd idx ho]; simp [show idx.val % 2 ≠ 0 by omega, hYc]
        · rw [hAeven idx h0 hl (by omega)]; simp [show idx.val % 2 = 0 by omega]
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact hDisjHelper i j hlt
    · exact (hDisjHelper j i hgt).symm
  · intro i
    have hiLt := i.isLt
    have hcs : i.castSucc.val = i.val := rfl
    have hs : i.succ.val = i.val + 1 := rfl
    by_cases h0 : i.val = 0
    · rw [hA0 i.castSucc (by omega), hAodd i.succ (by omega)]
      have hidx : (⟨(i.succ).val / 2, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, singleton_union, hzins ⟨0, by omega⟩]
      exact hfH _
    · by_cases hlast : i.val = 2 * k - 1
      · rw [hAodd i.castSucc (by omega), hAlast i.succ (by omega)]
        have hidx : (⟨(i.castSucc).val / 2, by omega⟩ : Fin k) =
            ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, union_singleton, hzins ⟨k - 1, by omega⟩]
        exact hfH _
      · by_cases hodd : i.val % 2 = 1
        · rw [hAodd i.castSucc (by omega),
              hAeven i.succ (by omega) (by omega) (by omega), union_singleton]
          exact hYadj ⟨(i.castSucc).val / 2, by omega⟩ _ (htT _)
        · rw [hAeven i.castSucc (by omega) (by omega) (by omega),
              hAodd i.succ (by omega), singleton_union]
          exact hYadj ⟨(i.succ).val / 2, by omega⟩ _ (htT _)

/-- Explicit uniform upper bound on the list size |M X|, depending only on (a, b, k). -/
def listBound (a b k : ℕ) : ℕ :=
  (a + b) + 2 * (2 * k + 1) * cost ((2 * k + 1) * (a + b)) k + k + k * k + (k - 1) * (1 + b)

/-- Section 2 builder: from a P_{2k}(a,b)-free (a+b)-graph H, construct u, S, M, W
with all properties required by PathLists.sharpSplit and Section 5. -/
theorem exists_lists_of_path_free {n a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hr : 3 ≤ a + b)
    (hk : 2 ≤ k) (H : Finset (Finset (Fin n))) (hH : ∀ E ∈ H, E.card = a + b)
    (hfree : ¬ OMA.S_arxiv_2003_00622.containsPath H (2 * k) a b) :
    ∃ (u : Finset (Fin n) → ℕ) (S M W : Finset (Fin n) → Finset (Fin n)),
      (∀ X, (M X).card ≤ listBound a b k) ∧
      (∀ A, A.card = a → 1 ≤ u A ∧ u A ≤ k) ∧
      (∀ A, A.card = a → (S A).card ≤ k - u A) ∧
      (∀ A, A.card = a → Disjoint (S A) A) ∧
      (∀ A, A.card = a → S A ⊆ M A) ∧
      (∀ A, A.card = a → blocks H a b (2 * u A) A (S A)) ∧
      (∀ A, A.card = a → ∀ i < u A, ∀ Z, Z.card ≤ k - i → Disjoint Z A →
        avoids H a b (2 * i) A (M A) Z) ∧
      (∀ B, B.card = b → ∀ j, 1 ≤ j → j ≤ k →
        (∀ Z, Z.card ≤ k - j → Disjoint Z B → avoids H b a (2 * j - 1) B (M B) Z) ∨
        ∃ T, T ⊆ M B ∧ T.card ≤ k - j ∧ Disjoint T B ∧ blocks H b a (2 * j - 1) B T) ∧
      (a = 1 → ∀ T, T.card = k - 1 →
        (W T).card ≤ (k - 1) * (1 + b) ∧ ∀ R, isSingRes H b T R → (R ∩ W T).Nonempty) ∧
      (a = 1 → ∀ y : Fin n, (S {y}).card = k - 1 → W (S {y}) ⊆ M {y}) := by
  classical
  let m := (2 * k + 1) * (a + b)
  -- Bounded supports for even-role and odd-role paths of every length l <= 2*k
  have hexEven : ∀ (l : ℕ) (X : Finset (Fin n)),
      ∃ F : Finset (Fin n), F.card ≤ cost m k ∧
        ∀ Z : Finset (Fin n), Z.card ≤ k → ∀ U, (l ≤ 2 * k ∧ path H a b l X U) → Disjoint Z U →
          ∃ V, (l ≤ 2 * k ∧ path H a b l X V) ∧ Disjoint Z V ∧ V ⊆ F := by
    intro l X
    exact smallSupport m k (fun U => l ≤ 2 * k ∧ path H a b l X U) (fun U hU =>
      (path_card_le hU.2).trans (Nat.mul_le_mul_right (a + b) (by omega)))
  choose Feven hFevenCard hFevenUse using hexEven
  have hexOdd : ∀ (l : ℕ) (X : Finset (Fin n)),
      ∃ F : Finset (Fin n), F.card ≤ cost m k ∧
        ∀ Z : Finset (Fin n), Z.card ≤ k → ∀ U, (l ≤ 2 * k ∧ path H b a l X U) → Disjoint Z U →
          ∃ V, (l ≤ 2 * k ∧ path H b a l X V) ∧ Disjoint Z V ∧ V ⊆ F := by
    intro l X
    exact smallSupport m k (fun U => l ≤ 2 * k ∧ path H b a l X U) (fun U hU => by
      have := path_card_le hU.2
      rw [Nat.add_comm b a] at this
      exact this.trans (Nat.mul_le_mul_right (a + b) (by omega)))
  choose Fodd hFoddCard hFoddUse using hexOdd
  let Fall : Finset (Fin n) → Finset (Fin n) := fun X =>
    X ∪ (range (2 * k + 1)).biUnion (fun l => Feven l X ∪ Fodd l X)
  have hFallCard : ∀ X, X.card ≤ a + b →
      (Fall X).card ≤ (a + b) + 2 * (2 * k + 1) * cost m k := by
    intro X hX
    calc
      (Fall X).card ≤ X.card + ((range (2 * k + 1)).biUnion (fun l => Feven l X ∪ Fodd l X)).card :=
        card_union_le _ _
      _ ≤ (a + b) + ∑ l ∈ range (2 * k + 1), (Feven l X ∪ Fodd l X).card :=
        Nat.add_le_add hX card_biUnion_le
      _ ≤ (a + b) + ∑ _l ∈ range (2 * k + 1), (cost m k + cost m k) :=
        Nat.add_le_add_left (sum_le_sum fun l _ =>
          (card_union_le _ _).trans (Nat.add_le_add (hFevenCard l X) (hFoddCard l X))) _
      _ = (a + b) + 2 * (2 * k + 1) * cost m k := by simp; ring
  -- Even threshold u A and witness S A
  have huEx : ∀ A : Finset (Fin n),
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ S : Finset (Fin n),
        S.card ≤ k - j ∧ Disjoint S A ∧ blocks H a b (2 * j) A S := by
    intro A
    refine ⟨k, by omega, le_rfl, ∅, by simp, disjoint_empty_left A, ?_⟩
    intro U hp _
    exact hfree (path_implies_containsPath hp)
  let u : Finset (Fin n) → ℕ := fun A => Nat.find (huEx A)
  have huSpec : ∀ A, 1 ≤ u A ∧ u A ≤ k ∧ ∃ S : Finset (Fin n),
      S.card ≤ k - u A ∧ Disjoint S A ∧ blocks H a b (2 * u A) A S :=
    fun A => Nat.find_spec (huEx A)
  have huMin : ∀ A j, j < u A → ¬ (1 ≤ j ∧ j ≤ k ∧ ∃ S : Finset (Fin n),
      S.card ≤ k - j ∧ Disjoint S A ∧ blocks H a b (2 * j) A S) :=
    fun A j hj => Nat.find_min (huEx A) hj
  choose S hScard hSdisj hSblk using fun A => (huSpec A).2.2
  -- Odd obstructions T_odd j B for each j in Icc 1 k
  let Todd : ℕ → Finset (Fin n) → Finset (Fin n) := fun j B =>
    if h : ∃ T : Finset (Fin n), T.card ≤ k - j ∧ Disjoint T B ∧ blocks H b a (2 * j - 1) B T
    then Classical.choose h
    else ∅
  have hToddCard : ∀ j B, (Todd j B).card ≤ k := by
    intro j B
    dsimp only [Todd]
    split_ifs with h
    · exact (Classical.choose_spec h).1.trans (Nat.sub_le k j)
    · simp
  -- Singleton matching transversals W T
  have hWex : ∀ T : Finset (Fin n),
      ∃ W : Finset (Fin n), W.card ≤ (k - 1) * (1 + b) ∧
        (a = 1 → T.card = k - 1 → ∀ R, isSingRes H b T R → (R ∩ W).Nonempty) := by
    intro T
    by_cases hcond : a = 1 ∧ T.card = k - 1
    · rcases hcond with ⟨ha1, hTc⟩
      subst ha1
      let F := H.filter (fun R => isSingRes H b T R)
      have hFcard : ∀ E ∈ F, E.card = 1 + b := fun E hE => hH E (mem_filter.mp hE).1
      have hFno : ¬ ∃ f : Fin k → Finset (Fin n),
          (∀ i, f i ∈ F) ∧ ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
        rintro ⟨f, hf, hfd⟩
        exact no_k_disjoint_isSingRes (by omega) hk H hH hfree T hTc
          ⟨f, fun i => (mem_filter.mp (hf i)).2, hfd⟩
      obtain ⟨W, hWc, hWhit⟩ := exists_transversal_of_no_k_disjoint (by omega : 1 ≤ 1 + b)
        (by omega : 1 ≤ k) F hFcard hFno
      exact ⟨W, hWc, fun _ _ R hR => hWhit R (mem_filter.mpr ⟨hR.1, hR⟩)⟩
    · refine ⟨∅, by simp, fun ha1 hTc => False.elim (hcond ⟨ha1, hTc⟩)⟩
  choose W hWcard hWhit using hWex
  -- Assemble M X
  let M : Finset (Fin n) → Finset (Fin n) := fun X =>
    if X.card = a ∨ X.card = b then
      Fall X ∪
      (if X.card = a then S X else ∅) ∪
      (if X.card = b then (Icc 1 k).biUnion (fun j => Todd j X) else ∅) ∪
      (if a = 1 ∧ X.card = 1 ∧ (S X).card = k - 1 then W (S X) else ∅)
    else ∅
  refine ⟨u, S, M, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Card bound on M X
    intro X
    dsimp only [M]
    by_cases hX : X.card = a ∨ X.card = b
    · rw [if_pos hX]
      have hXle : X.card ≤ a + b := by omega
      have h1 := hFallCard X hXle
      have h2 : (if X.card = a then S X else ∅).card ≤ k := by
        by_cases hXa : X.card = a
        · rw [if_pos hXa]
          exact (hScard X).trans (Nat.sub_le k (u X))
        · rw [if_neg hXa]; simp
      have h3 : (if X.card = b then (Icc 1 k).biUnion (fun j => Todd j X) else ∅).card ≤ k * k := by
        by_cases hXb : X.card = b
        · rw [if_pos hXb]
          calc
            ((Icc 1 k).biUnion (fun j => Todd j X)).card ≤ ∑ j ∈ Icc 1 k, (Todd j X).card :=
              card_biUnion_le
            _ ≤ ∑ _j ∈ Icc 1 k, k := sum_le_sum (fun j _ => hToddCard j X)
            _ = k * k := by simp
        · rw [if_neg hXb]; simp
      have h4 : (if a = 1 ∧ X.card = 1 ∧ (S X).card = k - 1 then W (S X) else ∅).card ≤
          (k - 1) * (1 + b) := by
        by_cases hXw : a = 1 ∧ X.card = 1 ∧ (S X).card = k - 1
        · rw [if_pos hXw]; exact hWcard (S X)
        · rw [if_neg hXw]; simp
      have hu1 := card_union_le (Fall X ∪ (if X.card = a then S X else ∅) ∪
        (if X.card = b then (Icc 1 k).biUnion (fun j => Todd j X) else ∅))
        (if a = 1 ∧ X.card = 1 ∧ (S X).card = k - 1 then W (S X) else ∅)
      have hu2 := card_union_le (Fall X ∪ (if X.card = a then S X else ∅))
        (if X.card = b then (Icc 1 k).biUnion (fun j => Todd j X) else ∅)
      have hu3 := card_union_le (Fall X) (if X.card = a then S X else ∅)
      unfold listBound
      dsimp only [m] at h1
      omega
    · rw [if_neg hX]; simp
  · -- (2) 1 <= u A <= k
    intro A _
    exact ⟨(huSpec A).1, (huSpec A).2.1⟩
  · -- (3) (S A).card <= k - u A
    intro A _
    exact hScard A
  · -- (4) Disjoint (S A) A
    intro A _
    exact hSdisj A
  · -- (5) S A subseteq M A
    intro A hA
    dsimp only [M]
    rw [if_pos (Or.inl hA), if_pos hA]
    exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  · -- (6) blocks H a b (2 * u A) A (S A)
    intro A _
    exact hSblk A
  · -- (7) avoids for all i < u A
    intro A hA i hi Z hZc hZA
    have hFallM : Fall A ⊆ M A := by
      dsimp only [M]
      rw [if_pos (Or.inl hA)]
      exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨A, ⟨hA, rfl⟩, hZA, ?_⟩
      exact subset_union_left.trans hFallM
    · have hi1 : 1 ≤ i := by omega
      have hik : i ≤ k := by have := (huSpec A).2.1; omega
      have hnb : ¬ blocks H a b (2 * i) A Z := by
        intro hblk
        exact huMin A i hi ⟨hi1, hik, Z, hZc, hZA, hblk⟩
      unfold blocks at hnb
      push Not at hnb
      obtain ⟨U, hpU, hdU⟩ := hnb
      have hl2k : 2 * i ≤ 2 * k := by omega
      obtain ⟨V, ⟨_, hpV⟩, hdV, hVF⟩ :=
        hFevenUse (2 * i) A Z (hZc.trans (Nat.sub_le k i)) U ⟨hl2k, hpU⟩ hdU
      refine ⟨V, hpV, hdV, hVF.trans ?_⟩
      have hsub : Feven (2 * i) A ⊆ Fall A := by
        intro x hx
        exact mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨2 * i, mem_range.mpr (by omega), mem_union.mpr (.inl hx)⟩))
      exact hsub.trans hFallM
  · -- (8) oddCase for B and every j in [1, k]
    intro B hB j hj1 hjk
    have hFallM : Fall B ⊆ M B := by
      dsimp only [M]
      rw [if_pos (Or.inr hB)]
      exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    by_cases hblk : ∃ T : Finset (Fin n),
        T.card ≤ k - j ∧ Disjoint T B ∧ blocks H b a (2 * j - 1) B T
    · right
      refine ⟨Todd j B, ?_, ?_⟩
      · have hsub : Todd j B ⊆ (Icc 1 k).biUnion (fun l => Todd l B) :=
          fun x hx => mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, hx⟩
        dsimp only [M]
        rw [if_pos (Or.inr hB), if_pos hB]
        exact (hsub.trans subset_union_right).trans subset_union_left
      · dsimp only [Todd]
        rw [dif_pos hblk]
        exact Classical.choose_spec hblk
    · left
      intro Z hZc hZB
      have hnb : ¬ blocks H b a (2 * j - 1) B Z :=
        fun hbZ => hblk ⟨Z, hZc, hZB, hbZ⟩
      unfold blocks at hnb
      push Not at hnb
      obtain ⟨U, hpU, hdU⟩ := hnb
      have hl2k : 2 * j - 1 ≤ 2 * k := by omega
      obtain ⟨V, ⟨_, hpV⟩, hdV, hVF⟩ :=
        hFoddUse (2 * j - 1) B Z (hZc.trans (Nat.sub_le k j)) U ⟨hl2k, hpU⟩ hdU
      refine ⟨V, hpV, hdV, hVF.trans ?_⟩
      have hsub : Fodd (2 * j - 1) B ⊆ Fall B := by
        intro x hx
        exact mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨2 * j - 1, mem_range.mpr (by omega), mem_union.mpr (.inr hx)⟩))
      exact hsub.trans hFallM
  · -- (9) W T properties when a = 1
    intro ha1 T hTc
    exact ⟨hWcard T, hWhit T ha1 hTc⟩
  · -- (10) W (S {y}) subseteq M {y} when a = 1 and (S {y}).card = k - 1
    intro ha1 y hSy
    have hcard1 : ({y} : Finset (Fin n)).card = 1 := card_singleton y
    have hcarda : ({y} : Finset (Fin n)).card = a := by omega
    have hcond : a = 1 ∧ ({y} : Finset (Fin n)).card = 1 ∧ (S {y}).card = k - 1 :=
      ⟨ha1, hcard1, hSy⟩
    dsimp only [M]
    rw [if_pos (Or.inl hcarda)]
    have hlast : (if a = 1 ∧ ({y} : Finset (Fin n)).card = 1 ∧ (S {y}).card = k - 1
        then W (S {y}) else ∅) = W (S {y}) := if_pos hcond
    rw [hlast]
    exact subset_union_right

/-- Section 5: exact retained-edge bound for the singleton case a = 1, b >= 2,
using W(S_{y}) subseteq M({y}) to rule out p = k - 1, q >= 1 outright. -/
theorem singletonGoodCount {n b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (H Hcent Hres : Finset (Finset (Fin n)))
    (ctr : Finset (Fin n) → Fin n)
    (u : Finset (Fin n) → ℕ) (S M W : Finset (Fin n) → Finset (Fin n))
    (hcentSub : Hcent ⊆ H) (hresSub : Hres ⊆ H) (hdisjCR : Disjoint Hcent Hres)
    (hcentCard : ∀ E ∈ Hcent, E.card = 1 + b)
    (hresCard : ∀ E ∈ Hres, E.card = 1 + b)
    (hctrMem : ∀ E ∈ Hcent, ctr E ∈ E)
    (hctrS : ∀ E ∈ Hcent, ∀ y ∈ E.erase (ctr E), ctr E ∈ S {y})
    (hcentDisjM : ∀ E ∈ Hcent, Disjoint (E.erase (ctr E)) (M {ctr E}))
    (hresDisjM : ∀ E ∈ Hres, ∀ x ∈ E, Disjoint (E.erase x) (M {x}))
    (huBnd : ∀ x : Fin n, 1 ≤ u {x} ∧ u {x} ≤ k)
    (hScard : ∀ x : Fin n, (S {x}).card ≤ k - u {x})
    (hSdisj : ∀ x : Fin n, Disjoint (S {x}) {x})
    (hSM : ∀ x : Fin n, S {x} ⊆ M {x})
    (hSblk : ∀ x : Fin n, blocks H 1 b (2 * u {x}) {x} (S {x}))
    (hShorter : ∀ x : Fin n, ∀ i < u {x}, ∀ Z, Z.card ≤ k - i → Disjoint Z {x} →
      avoids H 1 b (2 * i) {x} (M {x}) Z)
    (hWhit : ∀ T, T.card = k - 1 → ∀ R, isSingRes H b T R → (R ∩ W T).Nonempty)
    (hWM : ∀ y : Fin n, (S {y}).card = k - 1 → W (S {y}) ⊆ M {y}) :
    Hcent.card + Hres.card ≤ (k - 1) * n.choose b := by
  classical
  let Ys := (univ : Finset (Fin n)).powersetCard b
  let C : Finset (Fin n) → Finset (Fin n) := fun Y =>
    univ.filter (fun x => x ∉ Y ∧ insert x Y ∈ Hcent ∧ ctr (insert x Y) = x)
  let Q : Finset (Fin n) → Finset (Fin n) := fun Y =>
    univ.filter (fun x => x ∉ Y ∧ insert x Y ∈ Hres)
  let U : Finset (Fin n) → Finset (Fin n) := fun Y => C Y ∪ Q Y
  -- Basic per-Y structural facts
  have hCQdisj : ∀ Y, Disjoint (C Y) (Q Y) := by
    intro Y
    refine disjoint_left.mpr fun x hxC hxQ => ?_
    exact disjoint_left.mp hdisjCR (mem_filter.mp hxC).2.2.1 (mem_filter.mp hxQ).2.2
  have hCsubS : ∀ Y, ∀ y ∈ Y, C Y ⊆ S {y} := by
    intro Y y hy x hx
    obtain ⟨_, hxY, hE, hctr⟩ := mem_filter.mp hx
    have hyErase : y ∈ (insert x Y).erase (ctr (insert x Y)) := by
      rw [hctr, erase_insert hxY]
      exact hy
    simpa [hctr] using hctrS (insert x Y) hE y hyErase
  have hUdisjM : ∀ Y, ∀ x ∈ U Y, Disjoint Y (M {x}) := by
    intro Y x hx
    rcases mem_union.mp hx with hxC | hxQ
    · obtain ⟨_, hxY, hE, hctr⟩ := mem_filter.mp hxC
      have hd := hcentDisjM (insert x Y) hE
      rwa [hctr, erase_insert hxY] at hd
    · obtain ⟨_, hxY, hE⟩ := mem_filter.mp hxQ
      have hd := hresDisjM (insert x Y) hE x (mem_insert_self x Y)
      rwa [erase_insert hxY] at hd
  have hUedge : ∀ Y, ∀ x ∈ U Y, x ∉ Y ∧ insert x Y ∈ H := by
    intro Y x hx
    rcases mem_union.mp hx with hxC | hxQ
    · obtain ⟨_, hxY, hE, _⟩ := mem_filter.mp hxC
      exact ⟨hxY, hcentSub hE⟩
    · obtain ⟨_, hxY, hE⟩ := mem_filter.mp hxQ
      exact ⟨hxY, hresSub hE⟩
  -- p <= k - 1 for every b-set Y
  have hCcard : ∀ Y ∈ Ys, (C Y).card ≤ k - 1 := by
    intro Y hY
    have hYc : Y.card = b := (mem_powersetCard.mp hY).2
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Y.card by omega)
    have hle1 : (C Y).card ≤ (S {y}).card := card_le_card (hCsubS Y y hy)
    have hle2 : (S {y}).card ≤ k - u {y} := hScard y
    have hu1 : 1 ≤ u {y} := (huBnd y).1
    omega
  -- p + q <= k for every b-set Y
  have hUcard : ∀ Y ∈ Ys, (U Y).card ≤ k := by
    intro Y hY
    have hYc : Y.card = b := (mem_powersetCard.mp hY).2
    by_contra hgt
    have hUne : (U Y).Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image (U Y) (fun v => u {v}) hUne
    set j := u {x}
    have hj1 : 1 ≤ j := (huBnd x).1
    have hjk : j ≤ k := (huBnd x).2
    let Z := insert x (S {x})
    have hZcard : Z.card ≤ k - (j - 1) := by
      have h1 : Z.card ≤ (S {x}).card + 1 := card_insert_le x (S {x})
      have h2 : (S {x}).card ≤ k - j := hScard x
      omega
    have hZlt : Z.card < (U Y).card := by omega
    obtain ⟨z, hzU, hzZ⟩ := exists_mem_notMem_of_card_lt_card hZlt
    have hju : j - 1 < u {z} := by
      have := hxmin z hzU
      omega
    have hdZz : Disjoint Z {z} := disjoint_singleton_right.mpr hzZ
    obtain ⟨V, hpV, hdZV, hVM⟩ := hShorter z (j - 1) hju Z hZcard hdZz
    have hdYV : Disjoint Y V := (hUdisjM Y z hzU).mono_right hVM
    have hYzH : Y ∪ {z} ∈ H := by
      rw [union_singleton]
      exact (hUedge Y z hzU).2
    have hpYV : path H b 1 (2 * (j - 1) + 1) Y (Y ∪ V) :=
      ⟨hYc, {z}, V, hYzH, hdYV, hpV, rfl⟩
    have hxnotY : x ∉ Y := (hUedge Y x hxU).1
    have hxnotV : x ∉ V := disjoint_left.mp hdZV (mem_insert_self x (S {x}))
    have hdxYV : Disjoint {x} (Y ∪ V) := by
      rw [disjoint_singleton_left, mem_union]
      exact not_or.mpr ⟨hxnotY, hxnotV⟩
    have hxYH : {x} ∪ Y ∈ H := by
      rw [singleton_union]
      exact (hUedge Y x hxU).2
    have hpFull : path H 1 b (2 * j) {x} ({x} ∪ (Y ∪ V)) := by
      rw [show 2 * j = (2 * (j - 1) + 1) + 1 by omega]
      exact ⟨card_singleton x, Y, Y ∪ V, hxYH, hdxYV, hpYV, rfl⟩
    have hdSY : Disjoint (S {x}) Y := ((hUdisjM Y x hxU).mono_right (hSM x)).symm
    have hdSV : Disjoint (S {x}) V := hdZV.mono_left (subset_insert x (S {x}))
    have hdFull : Disjoint (S {x}) ({x} ∪ (Y ∪ V)) :=
      disjoint_union_right.mpr ⟨hSdisj x, disjoint_union_right.mpr ⟨hdSY, hdSV⟩⟩
    exact hSblk x ({x} ∪ (Y ∪ V)) hpFull hdFull
  -- Rule out p = k - 1 and q >= 1 via W(S {y}) subseteq M {y}
  have hNoExc : ∀ Y ∈ Ys, ¬ ((C Y).card = k - 1 ∧ (Q Y).Nonempty) := by
    intro Y hY ⟨hCp, ⟨z, hzQ⟩⟩
    have hYc : Y.card = b := (mem_powersetCard.mp hY).2
    obtain ⟨_, hzY, hzHres⟩ := mem_filter.mp hzQ
    let T := C Y
    let R := insert z Y
    have hdisjYT : Disjoint Y T := by
      refine disjoint_right.mpr fun t ht => (mem_filter.mp ht).2.1
    have hznotT : z ∉ T := disjoint_right.mp (hCQdisj Y) hzQ
    have hdisjRT : Disjoint R T := disjoint_insert_left.mpr ⟨hznotT, hdisjYT⟩
    have hRmem : isSingRes H b T R := by
      refine ⟨hresSub hzHres, hdisjRT, Y, subset_insert z Y, hYc, ?_⟩
      intro t ht
      exact hcentSub (mem_filter.mp ht).2.2.1
    obtain ⟨w, hw⟩ := hWhit T hCp R hRmem
    obtain ⟨hwR, hwW⟩ := mem_inter.mp hw
    have hYewPos : 0 < (Y.erase w).card := by
      by_cases hwy : w ∈ Y
      · rw [card_erase_of_mem hwy, hYc]; omega
      · rw [erase_eq_of_notMem hwy, hYc]; omega
    obtain ⟨y, hy⟩ := card_pos.mp hYewPos
    obtain ⟨hyw, hyY⟩ := mem_erase.mp hy
    have hTS : T ⊆ S {y} := hCsubS Y y hyY
    have hTc : T.card = k - 1 := hCp
    have hSyLe : (S {y}).card ≤ T.card := by
      have h1 := hScard y
      have h2 := (huBnd y).1
      omega
    have hSeq : S {y} = T := (Finset.eq_of_subset_of_card_le hTS hSyLe).symm
    have hwM : w ∈ M {y} := by
      have hsub := hWM y (by rw [hSeq]; exact hCp)
      rw [hSeq] at hsub
      exact hsub hwW
    have hyR : y ∈ R := mem_insert_of_mem hyY
    have hwErase : w ∈ R.erase y := mem_erase.mpr ⟨hyw.symm, hwR⟩
    exact disjoint_left.mp (hresDisjM R hzHres y hyR) hwErase hwM
  -- Double counting Hcent
  have hCountCent : Hcent.card = ∑ Y ∈ Ys, (C Y).card := by
    rw [← card_sigma]
    refine Finset.card_bij (fun E _ => ⟨E.erase (ctr E), ctr E⟩) ?_ ?_ ?_
    · intro E hE
      refine mem_sigma.mpr ⟨?_, ?_⟩
      · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
        rw [card_erase_of_mem (hctrMem E hE), hcentCard E hE]
        omega
      · refine mem_filter.mpr ⟨mem_univ _, notMem_erase _ _, ?_⟩
        rw [insert_erase (hctrMem E hE)]
        exact ⟨hE, rfl⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have h1 : E₁.erase (ctr E₁) = E₂.erase (ctr E₂) := congrArg Sigma.fst heq
      have h2 : ctr E₁ = ctr E₂ := by simpa using congrArg Sigma.snd heq
      rw [← insert_erase (hctrMem E₁ hE₁), ← insert_erase (hctrMem E₂ hE₂), h1, h2]
    · intro p hp
      obtain ⟨hY, hx⟩ := mem_sigma.mp hp
      obtain ⟨_, hxY, hE, hctr⟩ := mem_filter.mp hx
      refine ⟨insert p.2 p.1, hE, ?_⟩
      ext
      · dsimp only
        rw [hctr, erase_insert hxY]
      · simpa using hctr
  -- Double counting Hres
  have hCountRes : (1 + b) * Hres.card = ∑ Y ∈ Ys, (Q Y).card := by
    have hLHS : (1 + b) * Hres.card = (Hres.sigma (fun E => E)).card := by
      rw [card_sigma]
      calc
        (1 + b) * Hres.card = ∑ _E ∈ Hres, (1 + b) := by simp [mul_comm]
        _ = ∑ E ∈ Hres, E.card := sum_congr rfl (fun E hE => (hresCard E hE).symm)
    rw [hLHS, ← card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hE, hxE⟩ := mem_sigma.mp hp
      refine mem_sigma.mpr ⟨?_, ?_⟩
      · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
        dsimp only
        rw [card_erase_of_mem hxE, hresCard p.1 hE]
        omega
      · refine mem_filter.mpr ⟨mem_univ _, notMem_erase _ _, ?_⟩
        dsimp only
        rwa [insert_erase hxE]
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, hx₁⟩ := mem_sigma.mp hp₁
      obtain ⟨_, hx₂⟩ := mem_sigma.mp hp₂
      have h1 : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
      have h2 : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd heq
      have hE : p₁.1 = p₂.1 := by
        rw [← insert_erase hx₁, ← insert_erase hx₂, h1, h2]
      exact Sigma.ext hE (heq_of_eq h2)
    · intro q hq
      obtain ⟨hY, hx⟩ := mem_sigma.mp hq
      obtain ⟨_, hxY, hE⟩ := mem_filter.mp hx
      refine ⟨⟨insert q.2 q.1, q.2⟩, mem_sigma.mpr ⟨hE, mem_insert_self q.2 q.1⟩, ?_⟩
      ext
      · dsimp only
        rw [erase_insert hxY]
      · rfl
  -- Combine per-Y inequality and divide by 1 + b
  have hPerY : ∀ Y ∈ Ys, (1 + b) * (C Y).card + (Q Y).card ≤ (1 + b) * (k - 1) := by
    intro Y hY
    have hp := hCcard Y hY
    have hpq : (C Y).card + (Q Y).card ≤ k := by
      have := hUcard Y hY
      rwa [card_union_of_disjoint (hCQdisj Y)] at this
    by_cases hpeq : (C Y).card = k - 1
    · have hq0 : (Q Y).card = 0 := by
        by_contra hqne
        exact hNoExc Y hY ⟨hpeq, card_pos.mp (by omega)⟩
      rw [hpeq, hq0]
      omega
    · have hple : (C Y).card ≤ k - 2 := by omega
      have h1 : (1 + b) * (C Y).card + (Q Y).card =
          b * (C Y).card + ((C Y).card + (Q Y).card) := by ring
      have h2 : b * (C Y).card ≤ b * (k - 2) := Nat.mul_le_mul_left b hple
      have h3 : b * (k - 2) + k ≤ (1 + b) * (k - 1) := by
        have hk2 : k = (k - 2) + 2 := by omega
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        nlinarith
      omega
  have hSum : (1 + b) * (Hcent.card + Hres.card) ≤ (1 + b) * ((k - 1) * n.choose b) := by
    calc
      (1 + b) * (Hcent.card + Hres.card)
          = (1 + b) * Hcent.card + (1 + b) * Hres.card := by ring
      _ = (1 + b) * (∑ Y ∈ Ys, (C Y).card) + ∑ Y ∈ Ys, (Q Y).card := by
            rw [hCountCent, hCountRes]
      _ = ∑ Y ∈ Ys, ((1 + b) * (C Y).card + (Q Y).card) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ _Y ∈ Ys, (1 + b) * (k - 1) := sum_le_sum hPerY
      _ = Ys.card * ((1 + b) * (k - 1)) := by simp
      _ = (1 + b) * ((k - 1) * n.choose b) := by
            simp only [Ys, card_powersetCard, card_univ, Fintype.card_fin]
            ring
  exact Nat.le_of_mul_le_mul_left hSum (by omega)

end PathLists


/-! Join the uniform list construction, finite counts and exact denominator. -/

namespace PathLists
open Finset Filter OMA.S_arxiv_2003_00622

variable {n a b k D : ℕ} {H : Finset (Finset (Fin n))}
  {M S : Finset (Fin n) → Finset (Fin n)}

theorem SplitData.singleton (p : SplitData H 1 k D M S)
    (hn : 1 ≤ n) (hb : 2 ≤ b) (hk : 2 ≤ k) (size : ∀ E ∈ H, E.card = 1+b)
    (G : Finset (Finset (Fin n))) (sub : G ⊆ H) (keep : ∀ E ∈ G, retained M E)
    (u : Finset (Fin n) → ℕ) (W : Finset (Fin n) → Finset (Fin n))
    (ub : ∀ x : Fin n, 1 ≤ u {x} ∧ u {x} ≤ k)
    (sc : ∀ x : Fin n, (S {x}).card ≤ k - u {x})
    (sd : ∀ x : Fin n, Disjoint (S {x}) {x})
    (stop : ∀ x : Fin n, blocks H 1 b (2 * u {x}) {x} (S {x}))
    (short : ∀ x : Fin n, ∀ i < u {x}, ∀ Z : Finset (Fin n), Z.card ≤ k - i →
      Disjoint Z {x} → avoids H 1 b (2 * i) {x} (M {x}) Z)
    (wh : ∀ T : Finset (Fin n), T.card = k - 1 →
      ∀ R, isSingRes H b T R → (R ∩ W T).Nonempty)
    (wm : ∀ y : Fin n, (S {y}).card = k - 1 → W (S {y}) ⊆ M {y}) :
    G.card ≤ (k-1) * n.choose b := by
  classical
  let cent := G.filter fun E => (targets M E).card = 1
  let res := G.filter fun E => ¬ (targets M E).card = 1
  have cg : cent ⊆ G := filter_subset _ _
  have rg : res ⊆ G := filter_subset _ _
  have chooseCtr : ∀ E : Finset (Fin n), ∃ x, E ∈ cent → targets M E = {x} := by
    intro E
    by_cases h : E ∈ cent
    · obtain ⟨x,hx⟩ := card_eq_one.mp (mem_filter.mp h).2
      exact ⟨x,fun _ => hx⟩
    · exact ⟨⟨0,hn⟩,fun he => (h he).elim⟩
  choose ctr hc using chooseCtr
  have ctrMem (E) (he : E ∈ cent) : ctr E ∈ E := by
    have h : ctr E ∈ targets M E := by rw [hc E he]; simp
    exact (mem_filter.mp h).1
  have dis : Disjoint cent res := disjoint_left.mpr fun _ h j =>
    (mem_filter.mp j).2 (mem_filter.mp h).2
  have tot : cent.card + res.card = G.card :=
    card_filter_add_card_filter_not (s := G) (fun E => (targets M E).card = 1)
  rw [← tot]
  refine singletonGoodCount hb hk H cent res ctr u S M W (cg.trans sub) (rg.trans sub)
    dis (fun E h => size E (sub (cg h))) (fun E h => size E (sub (rg h))) ctrMem
    ?_ ?_ ?_ ub sc sd (fun x => p.sub {x} (card_singleton x)) stop short wh wm
  · intro E he y hy
    obtain ⟨ne,ye⟩ := mem_erase.mp hy
    exact p.center (sub (cg he)) (keep E (cg he)) (hc E he)
      (singleton_subset_iff.mpr ye) (card_singleton y) (by simpa using ne.symm)
  · intro E he
    refine disjoint_left.mpr fun y hy hm => ?_
    have hy' : y ∈ (E \ {ctr E}) ∩ M {ctr E} := by
      obtain ⟨ne,ye⟩ := mem_erase.mp hy
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨ye,by simpa using ne⟩,hm⟩
    have yt := target_of_hit (singleton_subset_iff.mpr (ctrMem E he)) hy'
    rw [hc E he,mem_singleton] at yt
    exact (mem_erase.mp hy).1 yt
  · intro E he x hx
    have eh := sub (rg he)
    have good := keep E (rg he)
    have sz := size E eh
    have full : targets M E = E := by
      rcases p.classify (by omega) (by omega) (by omega) eh sz good with one | h | h
      · exact ((mem_filter.mp he).2 one).elim
      · exact h.2
      · omega
    exact residualMiss good full (by omega) hx

def errorFactor (d D : ℕ) : ℕ := (2 ^ d * D) * (2 ^ (d+1) * D)

theorem finiteUpper (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a ≤ b) (hr : 3 ≤ a+b) (hk : 2 ≤ k)
    (size : ∀ E ∈ H, E.card = a+b) (free : ¬ containsPath H (2*k) a b) :
    H.card ≤ (k-1) * n.choose (a+b-1) +
      n.choose (a+b-2) * errorFactor (a+b-2) (listBound a b k) := by
  classical
  obtain ⟨u,S,M,W,small,ub,sc,sd,sm,stop,short,odd,wh,wm⟩ :=
    exists_lists_of_path_free ha hab hr hk H size free
  have p : SplitData H a k (listBound a b k) M S := by
    refine ⟨small,fun A ca => (sc A ca).trans (Nat.sub_le_sub_left (ub A ca).1 k),sm,?_⟩
    intro E he A ae ca sparse none
    have cb : (E \ A).card = b := by rw [card_sdiff_of_subset ae,size E he,ca]; omega
    have edge : A ∪ (E \ A) ∈ H := by rwa [union_sdiff_of_subset ae]
    obtain ⟨lo,hi⟩ := ub A ca
    exact sharpSplit lo hi ca cb edge disjoint_sdiff (sc A ca) (sd A ca) (stop A ca)
      (short A ca (u A - 1) (by omega)) (odd _ cb (u A) lo hi) sparse none
  let G := H.filter (retained M)
  let B := H.filter (fun E => ¬ retained M E)
  have sub : G ⊆ H := filter_subset _ _
  have keep : ∀ E ∈ G, retained M E := fun _ h => (mem_filter.mp h).2
  have good : G.card ≤ (k-1) * n.choose (a+b-1) := by
    by_cases h : a = 1
    · subst a
      rw [show 1+b-1 = b by omega]
      exact p.singleton hn (by omega) hk size G sub keep u W
        (fun x => ub _ (card_singleton x)) (fun x => sc _ (card_singleton x))
        (fun x => sd _ (card_singleton x)) (fun x => stop _ (card_singleton x))
        (fun x => short _ (card_singleton x)) (fun T ht => (wh rfl T ht).2) (wm rfl)
    exact p.ordinary (by omega) hab size G sub keep
  have bad := discardBound (d := a+b-2) small B (fun E he => by
    rw [size E (mem_filter.mp he).1]; omega) (fun _ he => (mem_filter.mp he).2)
  rw [Fintype.card_fin] at bad
  have tot : G.card + B.card = H.card := card_filter_add_card_filter_not (s := H) (retained M)
  rw [← tot]
  exact Nat.add_le_add good bad

theorem upper : BlowupTeam.Base.H4 := by
  intro a b k ha _ hr hab hk ε he
  let d := a+b-2
  let C := errorFactor d (listBound a b k)
  filter_upwards [eventually_ge_atTop 1,crosscutTransfer (k-1) d C (by omega) ε he] with n hn tr
  intro H hh free
  have size : ∀ E ∈ H, E.card = a+b :=
    fun _ h => (mem_powersetCard.mp (mem_powerset.mp hh h)).2
  have h := finiteUpper hn ha hab hr hk size free
  have result := tr H.card (by rw [show d+1 = a+b-1 by unfold d; omega]; exact h)
  rw [show d+2 = a+b by unfold d; omega] at result
  exact result

end PathLists

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_00622.main :=
  BlowupTeam.Base.main BlowupTeam.Base.step1 BlowupTeam.Base.step2
    BlowupTeam.Base.step3 PathLists.upper
