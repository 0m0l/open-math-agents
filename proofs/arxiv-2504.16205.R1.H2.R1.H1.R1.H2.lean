import OMAReductions.R_arxiv_2504_16205_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @magnusbjorklof
/-!
Every generating triple with a repeated nonzero difference is a translate
of either {0, a, -a} or {0, a, h} where h is a nonzero involution.
We construct two permutations explicitly. Each right vertex joins the
left vertices on either side of it. The prescribed endpoint comes last,
so every subset of gaps has distinct representatives, even without the
interval assumption.
-/
namespace HaarOrders
open Finset
def Valid (m : ℕ) (u : ℕ → ℕ) :=
  (∀ i, i < m → u i < m) ∧ (∀ i j, i < m → j < m → u i = u j → i = j)

def Order (m d : ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∃ L R : ℕ → ℕ, Valid m L ∧ Valid m R ∧ L 0 = 0 ∧ R (m-1) = d ∧
    (∀ i, i < m → E (L i) (R i)) ∧ ∀ i, i+1 < m → E (L (i+1)) (R i)

-- Walk up to d, then fold the suffix back on itself in steps of two.
def railL (m d i : ℕ) :=
  if i ≤ d then i else if 2*i < m+d then 2*i-d else 2*m+d-1-2*i
def railR (m d i : ℕ) :=
  if i < d then i else if i+1 = m then d else
  if 2*i+1 < m+d then 2*i-d+1 else 2*m+d-2-2*i

set_option maxHeartbeats 1500000 in
theorem rails (m d : ℕ) (hd : d < m) :
    Order m d (fun x y => x = y ∨ x+1 = y ∨ y+1 = x) := by
  refine ⟨railL m d, railR m d, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp only [railL,railR] at * <;> split_ifs at * <;> omega

-- Label the right vertices by the left ends of the matching of offset c+a.
-- Each remaining edge joins consecutive two-element blocks, cyclically.
def Link (m x y : ℕ) : Prop :=
  x = y ∨ y / 2 + 1 = x / 2 ∨ (y / 2 + 1 = m / 2 ∧ x / 2 = 0)

-- Two decreasing sweeps for the matching edge at the origin.
def loopL (k i : ℕ) :=
  if i = 0 then 0 else if i < k then 2*k-2*i else
    if i = k then 1 else 4*k+1-2*i
def loopR (k i : ℕ) := if i+1 = 2*k then 0 else loopL k (i+1)

set_option maxHeartbeats 1500000 in
theorem loopOrder (k : ℕ) (hk : 0 < k) : Order (2*k) 0 (Link (2*k)) := by
  refine ⟨loopL k, loopR k, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp only [loopR,loopL,Link] at * <;> split_ifs at * <;> omega

-- Visit both labels of blocks 1 through b. Split the remaining blocks
-- between an outward and a return sweep, ending at right label 2*b+1.
def tourL (k b i : ℕ) :=
  if i = 0 then 0 else if i ≤ 2*b then (if i%2 = 1 then i+2 else i)
  else if i < k+b then 2*i-2*b else if i = k+b then 1 else 4*k+2*b+1-2*i

def tourR (k b i : ℕ) :=
  if i ≤ 2*b then i else if i < k+b then 2*i-2*b else 4*k+2*b-1-2*i

set_option maxHeartbeats 3500000 in
theorem tour (k b : ℕ) (hb : b < k) : Order (2*k) (2*b+1) (Link (2*k)) := by
  refine ⟨tourL k b, tourR k b, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp only [tourR,tourL,Link] at * <;> split_ifs at * <;> omega


-- Swapping both copies of a block preserves incidence.
def flip (b i : ℕ) := if i / 2 = b then (if i % 2 = 0 then i+1 else i-1) else i

theorem necklace (k d : ℕ) (hd : d < 2*k) : Order (2*k) d (Link (2*k)) := by
  by_cases h : d = 0
  · subst d
    exact loopOrder k (by omega)
  let b := d / 2
  have hb : b < k := by unfold b; omega
  by_cases hodd : d = 2*b+1
  · rw [hodd]
    exact tour k b hb
  have he : d = 2*b := by unfold b at *; omega
  have hpos : 0 < b := by omega
  have hv : Valid (2*k) (flip b) := by
    constructor <;> intros <;> simp only [flip] at * <;> split_ifs at * <;> omega
  have hom : ∀ i j, Link (2*k) i j → Link (2*k) (flip b i) (flip b j) := by
    intro i j hh
    have e : ∀ x, flip b x / 2 = x / 2 := by
      intro x
      unfold flip
      split_ifs <;> omega
    unfold Link at *
    rw [e,e]
    exact hh.imp (congrArg (flip b)) id
  have comp : ∀ f, Valid (2*k) f → Valid (2*k) (fun i => flip b (f i)) := by
    intro f hf
    exact ⟨fun i hi => hv.1 _ (hf.1 i hi), fun i j hi hj eq =>
      hf.2 i j hi hj (hv.2 _ _ (hf.1 i hi) (hf.1 j hj) eq)⟩
  obtain ⟨L,R,hl,hr,h0,h1,a,c⟩ := tour k b hb
  refine ⟨_,_,comp L hl,comp R hr,?_,?_,fun i hi => hom _ _ (a i hi),
    fun i hi => hom _ _ (c i hi)⟩
  · rw [h0]; unfold flip; split_ifs <;> omega
  · rw [h1]; unfold flip; split_ifs <;> omega

variable {n : ℕ} {S : Finset (ZMod (n+1))}
def Goal (S : Finset (ZMod (n+1))) (d : ZMod (n+1)) : Prop :=
  ∃ L : Fin (n+1) ≃ ZMod (n+1),
    L 0 = 0 ∧ d - L (Fin.last n) ∈ S ∧
    ∀ s : Finset (Fin n), s.card ≤ (s.biUnion fun i => univ.filter fun z =>
      z ≠ d ∧ z - L i.castSucc ∈ S ∧ z - L i.succ ∈ S).card

def One (A : ℕ → ZMod (n+1)) : Prop :=
  ∀ i j, i < n+1 → j < n+1 → A i = A j → i = j

lemma covers (A : ℕ → ZMod (n+1)) (h : One A) (d : ZMod (n+1)) :
    ∃ i < n+1, A i = d := by
  have hh : Function.Bijective (fun i : Fin (n+1) => A i.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩
    exact fun i j he => Fin.ext (h _ _ i.isLt j.isLt he)
  obtain ⟨i,hi⟩ := hh.2 d
  exact ⟨_,i.isLt,hi⟩

lemma realize (A B : ℕ → ZMod (n+1)) (hA : One A) (hB : One B) (ha : A 0 = 0)
    (E : ℕ → ℕ → Prop) (edge : ∀ i j, i < n+1 → j < n+1 → E i j → B j - A i ∈ S)
    (make : ∀ d, d < n+1 → Order (n+1) d E) (d : ZMod (n+1)) : Goal S d := by
  obtain ⟨j,hj,rfl⟩ := covers B hB d
  obtain ⟨L,R,hl,hr,hl0,hrn,along,across⟩ := make j hj
  have li : Function.Injective (fun i : Fin (n+1) => A (L i.val)) := by
    intro i k he
    exact Fin.ext (hl.2 _ _ i.isLt k.isLt (hA _ _ (hl.1 _ i.isLt) (hl.1 _ k.isLt) he))
  let l := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨li, by simp [ZMod.card]⟩)
  change R n = j at hrn
  refine ⟨l, show A (L 0) = 0 by rw [hl0, ha], ?_, ?_⟩
  · rw [← hrn]
    exact edge _ _ (hl.1 n (by omega)) (hr.1 n (by omega)) (along n (by omega))
  intro s
  apply card_le_card_of_injOn (fun i : Fin n => B (R i.val))
  · intro i hi
    refine mem_biUnion.mpr ⟨i,hi, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · intro he
      rw [← hrn] at he
      have hh := hr.2 i.val n (by omega) (by omega)
        (hB _ _ (hr.1 i.val (by omega)) (hr.1 n (by omega)) he)
      omega
    · exact edge _ _ (hl.1 i.val (by omega)) (hr.1 i.val (by omega)) (along i.val (by omega))
    · exact edge _ _ (hl.1 (i.val+1) (by omega)) (hr.1 i.val (by omega)) (across i.val (by omega))
  · intro i _ k _ he
    exact Fin.ext (hr.2 i.val k.val (by omega) (by omega)
      (hB _ _ (hr.1 i.val (by omega)) (hr.1 k.val (by omega)) he))


lemma cancel (hs : 0 ∈ S) (ht : AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤)
    (x t : ZMod (n+1)) (h : ∀ s ∈ S, x*s = t) : x = 0 := by
  have hz : t = 0 := by simpa using (h 0 hs).symm
  have h1 : (1 : ZMod (n+1)) ∈ AddSubgroup.closure (S : Set (ZMod (n+1))) := by simp [ht]
  have hx : x * 1 = 0 := by
    refine AddSubgroup.closure_induction (p := fun y _ => x*y = 0) ?_ (mul_zero _) ?_ ?_ h1
    · exact fun a ha => (h a ha).trans hz
    · intro a b _ _ ha hb; rw [mul_add,ha,hb,add_zero]
    · intro a _ ha; rw [mul_neg,ha,neg_zero]
  simpa using hx

lemma progression (hs : 0 ∈ S) (ht : AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤)
    (c a : ZMod (n+1)) (eq : S = {c, c+a, c-a}) (d : ZMod (n+1)) : Goal S d := by
  let A := fun i : ℕ => (i : ZMod (n+1))*a
  have hi : One A := by
    intro i j il jl h
    have hz : ((i : ZMod (n+1))-j)*a = 0 := by rw [sub_mul,sub_eq_zero]; exact h
    have hh := cancel hs ht ((i : ZMod (n+1))-j) (((i : ZMod (n+1))-j)*c) (by
      intro s hm
      rw [eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl|rfl|rfl <;> simp [mul_add,mul_sub,hz])
    have hv := congrArg ZMod.val (sub_eq_zero.mp hh)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] using hv
  refine realize A (fun i => A i + c) hi (fun i j il jl h => hi i j il jl (add_right_cancel h))
    (by simp [A]) _ ?_ (rails (n+1)) d
  intro i j _ _ h
  simp only [eq,mem_insert,mem_singleton,A]
  rcases h with rfl|rfl|rfl
  · left; ring
  · right; left; push_cast; ring
  · right; right; push_cast; ring


lemma half (x : ZMod (n+1)) (h : x+x = 0) : x = 0 ∨ x.val+x.val = n+1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have he := congrArg ZMod.val h
  rw [ZMod.val_add, ZMod.val_zero] at he
  have hl := x.val_lt
  have hp : x.val ≠ 0 := by
    intro hh
    apply hx
    apply ZMod.val_injective
    simpa using hh
  rw [Nat.mod_eq_sub_mod (show n+1 ≤ x.val+x.val by
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at he
    omega), Nat.mod_eq_of_lt (by omega)] at he
  have hn : n+1 ≤ x.val+x.val := by
    by_contra! hlt
    have hh := congrArg ZMod.val h
    rw [ZMod.val_add, ZMod.val_zero,Nat.mod_eq_of_lt hlt] at hh
    omega
  omega

-- Doubling kills h, so equality of paired labels forces equal block indices.
lemma paired (hs : 0 ∈ S) (ht : AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤)
    (c a h : ZMod (n+1)) (eq : S = {c, c+a, c+h})
    (hn : h ≠ 0) (hh : h+h = 0) (d : ZMod (n+1)) : Goal S d := by
  let k := h.val
  have hk : 2*k = n+1 := by
    have := (half h hh).resolve_left hn
    unfold k
    omega
  have torsion : ∀ x : ZMod (n+1), x+x = 0 → x = 0 ∨ x = h := by
    intro x hx
    rcases half x hx with e|e
    · exact Or.inl e
    · right
      apply ZMod.val_injective
      unfold k at hk
      omega
  let A := fun i : ℕ => (((i/2 : ℕ) : ZMod (n+1))*a + (if i%2 = 0 then 0 else h))
  have dbl : ∀ i, A i + A i = ((↑(i/2 : ℕ) : ZMod (n+1)) + ↑(i/2 : ℕ))*a := by
    intro i
    unfold A
    rw [add_mul,add_add_add_comm]
    split <;> simp [hh]
  have hi : One A := by
    intro i j il jl he
    let x := (↑(i/2 : ℕ) : ZMod (n+1)) - ↑(j/2 : ℕ)
    have hx : (x+x)*a = 0 := by
      unfold x
      rw [sub_add_sub_comm,sub_mul,← dbl,← dbl,he, sub_self]
    have hx' : (x+x)*h = 0 := by rw [add_mul,← mul_add,hh,mul_zero]
    have hz := cancel hs ht (x+x) ((x+x)*c) (by
      intro s hm
      rw [eq] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl|rfl|rfl <;> simp [mul_add,hx,hx'])
    have ev : ((↑(i/2+i/2 : ℕ) : ZMod (n+1))) = ↑(j/2+j/2 : ℕ) := by
      unfold x at hz
      rw [sub_add_sub_comm, sub_eq_zero] at hz
      simpa only [Nat.cast_add] using hz
    have hv := congrArg ZMod.val ev
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    have eqb : i/2 = j/2 := by omega
    unfold A at he
    rw [eqb] at he
    have hem := add_left_cancel he
    split_ifs at hem <;> first | omega | exact (hn hem).elim | exact (hn hem.symm).elim
  have cross : ∀ i j, i < n+1 → j < n+1 → Link (n+1) i j →
      A j + a + c - A i ∈ S := by
    intro i j il jl he
    rw [eq]
    simp only [mem_insert,mem_singleton]
    rcases he with rfl|e
    · right; left; ring
    let u := A j + a - A i
    have hu : u+u = 0 := by
      unfold u
      rw [sub_add_sub_comm, add_add_add_comm,dbl,dbl]
      rcases e with e|⟨e,f⟩
      · rw [← e]
        push_cast
        ring
      · have hb : j/2+j/2+2 = n+1 := by omega
        have hcast : ((↑(j/2 : ℕ) : ZMod (n+1)) + ↑(j/2 : ℕ) + 2) = 0 := by
          have hc := congrArg (fun r : ℕ => (r : ZMod (n+1))) hb
          change (↑(j/2+j/2+2 : ℕ) : ZMod (n+1)) = ↑(n+1 : ℕ) at hc
          rw [ZMod.natCast_self] at hc
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hc
        rw [f,Nat.cast_zero,add_zero,zero_mul,sub_zero]
        linear_combination a * hcast
    have ee : A j + a + c - A i = c+u := by unfold u; ring
    rw [ee]
    rcases torsion u hu with h0|h1
    · left; rw [h0, add_zero]
    · right; right; rw [h1]
  refine realize A (fun i => A i + a + c) hi
    (fun i j il jl e => hi i j il jl (add_right_cancel (add_right_cancel e)))
    (by simp [A]) _ cross ?_ d
  rw [← hk]
  exact necklace k


lemma three (hc : S.card = 3) {x y z : ZMod (n+1)}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    S = {x,y,z} := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  · simp [hc,hxy,hxz,hyz]

lemma solve (hs : 0 ∈ S) (hc : S.card = 3)
    (ht : AddSubgroup.closure (S : Set (ZMod (n+1))) = ⊤)
    (a b c e : ZMod (n+1)) (ha : a ∈ S) (hb : b ∈ S) (hC : c ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hd : a-b = c-e) (hac : a ≠ c) (d : ZMod (n+1)) : Goal S d := by
  have hce : c ≠ e := sub_ne_zero.mp (hd ▸ sub_ne_zero.mpr hab)
  have hbe : b ≠ e := by
    rintro rfl
    apply hac; linear_combination hd
  by_cases hbc : b = c
  · subst c
    by_cases hae : a = e
    · subst e
      obtain ⟨z,hz,hza,hzb⟩ : ∃ z ∈ S, z ≠ a ∧ z ≠ b := by
        by_contra! h
        have hsub : S ⊆ {a,b} := by
          intro z hz
          simp only [mem_insert,mem_singleton]
          exact or_iff_not_imp_left.mpr (h z hz)
        have h' := card_le_card hsub
        simp [hc,hab] at h'
      apply paired hs ht a (z-a) (b-a) _ (sub_ne_zero.mpr hab.symm) _ d
      · simpa only [show a+(z-a) = z by abel, show a+(b-a) = b by abel] using three hc ha hz hb hza.symm hab hzb
      · linear_combination -hd
    · apply progression hs ht b (a-b) _ d
      have hh : b - (a-b) = e := by rw [hd]; abel
      rw [hh,show b+(a-b) = a by abel]
      exact three hc hb ha he hab.symm hbe hae
  · have eq := three hc ha hb hC hab hac hbc
    rw [eq] at he
    simp only [mem_insert,mem_singleton] at he
    have ee : e = a := he.resolve_right (not_or.mpr ⟨hbe.symm,hce.symm⟩)
    subst e
    apply progression hs ht a (b-a) _ d
    have hh : a - (b-a) = c := by linear_combination hd
    rw [hh,show a+(b-a) = b by abel]
    exact eq

end HaarOrders

theorem OMA.solution : OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R1.H2 := by
  intro n S hs hc ht rep d
  obtain ⟨a,ha,b,hb,c,hC,e,he,hab,hd,hac⟩ := rep
  obtain ⟨L,h0,hl,hh⟩ := HaarOrders.solve hs hc ht a b c e ha hb hC he hab hd hac d
  exact ⟨L,h0,hl,fun s _ => hh s⟩

