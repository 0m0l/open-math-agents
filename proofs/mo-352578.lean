import OMAStatements.S_mo_352578
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
Crux: a uniform bit budget gives a finite union of partial matchings.
Conversely a finite family has a common bit budget. To separate from
mere bounded geometry, diagonalize against the finite output sets.
-/

open Nat.Partrec OMA.S_mo_352578 Finset
namespace Mutual

def menu (r : RelationN) : Prop :=
  ∃ S : Finset Code, ∀ x y, r x y →
    (∃ p ∈ S, y ∈ p.eval x) ∧ (∃ q ∈ S, x ∈ q.eval y)

lemma equivalence (r : RelationN) : near r ↔ menu r := by
  classical
  constructor
  · rintro ⟨k,h⟩
    refine ⟨(range (2^k)).image Code.ofNatCode, ?_⟩
    intro x y he
    obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := h x y he
    exact ⟨⟨_,mem_image_of_mem _ (mem_range.mpr hp),e⟩,_,mem_image_of_mem _ (mem_range.mpr hq),d⟩
  · rintro ⟨S,h⟩
    let k := S.sup Encodable.encode
    have H (x y : ℕ) (p : Code) (hp : p ∈ S) (e : y ∈ p.eval x) : short k x y := by
      refine ⟨Encodable.encode p,(le_sup hp).trans_lt (Nat.lt_two_pow_self (n := k)),?_⟩
      rw [← Code.ofNatCode_eq, Denumerable.ofNat_encode]
      exact e
    refine ⟨k,fun x y he => ?_⟩
    obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := h x y he
    exact ⟨H x y p hp e,H y x q hq d⟩

lemma basic (p q : Code) : near (step p q) := by
  classical
  exact (equivalence _).mpr ⟨{p,q},fun x y h => ⟨⟨p,by simp,h.1⟩,q,by simp,h.2⟩⟩

lemma coarseLaws : Coarse near := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (equivalence _).mpr
    refine ⟨{Code.id},?_⟩
    rintro x _ rfl
    simp
  · rintro r s ⟨k,h⟩ hs
    exact ⟨k,fun x y e => h x y (hs x y e)⟩
  · intro r s hr hs
    obtain ⟨R,hR⟩ := (equivalence r).mp hr
    obtain ⟨S,hS⟩ := (equivalence s).mp hs
    apply (equivalence _).mpr
    refine ⟨R ∪ S,?_⟩
    rintro x y (h|h)
    · obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := hR _ _ h
      exact ⟨⟨p,mem_union_left _ hp,e⟩,q,mem_union_left _ hq,d⟩
    · obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := hS _ _ h
      exact ⟨⟨p,mem_union_right _ hp,e⟩,q,mem_union_right _ hq,d⟩
  · rintro r ⟨k,h⟩
    exact ⟨k,fun x y e => (h y x e).symm⟩
  · intro r s hr hs
    obtain ⟨R,hR⟩ := (equivalence r).mp hr
    obtain ⟨S,hS⟩ := (equivalence s).mp hs
    let T := R ∪ S
    apply (equivalence _).mpr
    refine ⟨(T ×ˢ T).image (fun z => z.1.comp z.2),?_⟩
    rintro x z ⟨y,hxy,hyz⟩
    obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := hR _ _ hxy
    obtain ⟨⟨u,hu,a⟩,v,hv,b⟩ := hS _ _ hyz
    exact ⟨⟨u.comp p,mem_image.mpr ⟨(u,p),mem_product.mpr ⟨mem_union_right _ hu,
      mem_union_left _ hp⟩,rfl⟩,by rw [Code.eval]; exact Part.mem_bind e a⟩,
      q.comp v,mem_image.mpr ⟨(q,v),mem_product.mpr ⟨mem_union_left _ hq,
      mem_union_right _ hv⟩,rfl⟩,by rw [Code.eval]; exact Part.mem_bind b d⟩

lemma least (E : RelationN → Prop) (h : Coarse E) (gen : ∀ p q, E (step p q))
    (r : RelationN) (hr : near r) : E r := by
  classical
  have join (F : Finset (Code × Code)) :
      E (fun x y => ∃ a ∈ F, step a.1 a.2 x y) := by
    induction F using Finset.induction_on with
    | empty => exact h.2.1 _ _ h.1 (by simp)
    | @insert a F _ ih =>
      refine h.2.1 _ _ (h.2.2.1 _ _ (gen a.1 a.2) ih) ?_
      rintro x y ⟨b,hb,e⟩
      rcases mem_insert.mp hb with rfl|hb
      · exact Or.inl e
      · exact Or.inr ⟨b,hb,e⟩
  obtain ⟨S,hs⟩ := (equivalence r).mp hr
  refine h.2.1 _ _ (join (S ×ˢ S)) ?_
  intro x y he
  obtain ⟨⟨p,hp,e⟩,q,hq,d⟩ := hs _ _ he
  exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,e,d⟩

open Classical in
noncomputable def out (x : ℕ) (p : Code) := (p.eval x).getOrElse 0

lemma output {x y : ℕ} {p : Code} (h : y ∈ p.eval x) : out x p = y := by
  classical
  unfold out
  rw [Part.getOrElse_of_dom _ h.choose, Part.get_eq_of_mem h]

lemma finite (S : Set ℕ) : near (fun x y => x ∈ S ∧ y ∈ S) ↔ S.Finite := by
  classical
  rw [equivalence]
  constructor
  · rintro ⟨T,ht⟩
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    refine (T.finite_toSet.image (out x)).subset ?_
    intro y hy
    obtain ⟨p,hp,e⟩ := (ht x y ⟨hx,hy⟩).1
    exact ⟨p,hp,output e⟩
  · intro hs
    refine ⟨hs.toFinset.image Code.const,?_⟩
    rintro x y ⟨hx,hy⟩
    exact ⟨⟨Code.const y,mem_image_of_mem _ (hs.mem_toFinset.mpr hy),by simp⟩,
      Code.const x,mem_image_of_mem _ (hs.mem_toFinset.mpr hx),by simp⟩

lemma diagonal : ∃ f : ℕ → ℕ, StrictMono f ∧ ¬ near (fun x y => f x = y) := by
  let B (n : ℕ) := (range (2^n)).sup (fun i => out n (Code.ofNatCode i))
  let f (n : ℕ) := (range (n+1)).sup B + (n+1)
  refine ⟨f,?_,?_⟩
  · intro n m h
    exact Nat.add_lt_add_of_le_of_lt (sup_mono (range_mono (Nat.succ_le_succ h.le)))
      (Nat.succ_lt_succ h)
  · rintro ⟨k,h⟩
    obtain ⟨i,hi,e⟩ := (h k (f k) rfl).1
    have le : f k ≤ B k := (output e).symm.le.trans (le_sup (f := fun i => out k (Code.ofNatCode i)) (mem_range.mpr hi))
    have hB : B k ≤ (range (k+1)).sup B := le_sup (mem_range.mpr (Nat.lt_succ_self k))
    exact (Nat.not_succ_le_self _) (by unfold f at le; omega : k.succ ≤ k)

end Mutual

theorem OMA.solution : type_of% @OMA.S_mo_352578.main :=
  ⟨Mutual.coarseLaws,Mutual.basic,Mutual.least,Mutual.finite,Mutual.diagonal⟩
