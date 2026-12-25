import OMAReductions.R_sync_avoiding_word_2n_2_R1
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Two-step fibres in the high-rank case of the avoiding-word problem

Credit: @yizhizhangxiu. Parent by @Qwert-ly (#353551). Alphabet
restriction by @qixingyiguan (#353915). The simulation extends my
seven-state work in #356966. No seven-state result is assumed.

A word of length at most two with a single external preimage of q
makes two coordinates mandatory. Merge them and use a family of maps
to represent each old letter. The minimum rank argument below proves
that the resulting machine synchronizes. The simulation costs at most
two letters and decreases each rank by at most one.

Thus a smallest high-rank counterexample with such a word must have
eight states or a letter of rank five. The other case has no short
external singleton fibre. All three alphabet sizes can be fixed.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H3_R1

open OMA.S_sync_avoiding_word_2n_2

section Geometry
variable {α : Type} [DecidableEq α] {q t : α} {P A : Finset α}
  {f : α → α} {G : (α → α) → Prop}

-- For fixed f and p missing from f(P), choose an external output b.
-- We need two maps exchanging the outputs on q and on the p-fibre.
private lemma exchange (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → G g)
    (p : α) (hp : p ∈ P) (miss : p ∉ P.image f)
    (b : α) (bo : b ∉ P) (choice : b ∈ P.image f ∨ P.image f ⊆ P) :
    ∃ g h, G g ∧ G h ∧ g q = q ∧ h q = b ∧
      (∀ x, x ∉ P → f x = p → g x = b ∧ h x = q) ∧
      (∀ x, x ∉ P → f x ≠ p → g x = h x) ∧
      (∀ x, x ∉ P → f x ∉ P → g x = f x) ∧
      (∀ x, x ∉ P → f x ∈ P → f x ∈ P.image f → g x = q) ∧
      (b ∈ P.image f → ∀ X : Finset α, q ∈ X → P ⊆ (insert t X).image f →
        X.image g ⊆ (insert t X).image f) := by
  have qp : q ∈ P := by simp [ep]
  have tp : t ∈ P := by simp [ep]
  have sel : ∃ c, (c = q ∨ (c ∉ P ∧ c ∈ P.image f ∧ ∀ x ∈ P, f x ∉ P)) ∧
      ∀ y ∈ P.image f, y ∉ P → y = b ∨ y = c := by
    by_cases ex : ∃ c ∈ P.image f, c ∉ P ∧ c ≠ b
    · obtain ⟨c,hc,co,cb⟩ := ex
      have hb := choice.resolve_right fun sub => co (sub hc)
      have eq : ({c,b} : Finset α) = P.image f := by
        refine Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hb)) ?_
        rw [Finset.card_pair cb]
        exact Finset.card_image_le.trans (by rw [ep,Finset.card_pair qt])
      refine ⟨c,.inr ⟨co,hc,?_⟩,?_⟩
      · intro x hx
        have h := Finset.mem_image_of_mem f hx
        rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with h|h
        · rw [h]; exact co
        · rw [h]; exact bo
      · intro y hy _
        rw [← eq,Finset.mem_insert,Finset.mem_singleton] at hy
        exact Or.symm hy
    · exact ⟨q,.inl rfl,fun y hy yo => .inl (Classical.byContradiction fun n => ex ⟨y,hy,yo,n⟩)⟩
  obtain ⟨c,cc,cov⟩ := sel
  let g := fun x => if x ∈ P then q else if f x = p then b else if f x ∈ P then c else f x
  let h := fun x => if x ∈ P then b else if f x = p then q else if f x ∈ P then c else f x
  have make (j : α → α) (s r : α) (js : j q = s)
      (atP : ∀ x ∈ P, j x = s) (atO : ∀ x, x ∉ P →
        j x = if f x = p then r else if f x ∈ P then c else f x)
      (swap : (s = q ∧ r = b) ∨ (s = b ∧ r = q)) : G j := by
    have nq : q ∈ A := (ea q).2 qt
    have nb : b ∈ A := (ea b).2 fun e => bo (e.symm ▸ tp)
    have nc : c ∈ A := by
      rcases cc with e|e
      · exact e.symm ▸ nq
      · exact (ea c).2 fun h => e.1 (h.symm ▸ tp)
    apply sim
    · intro x _
      by_cases xp : x ∈ P
      · rw [atP x xp]; rcases swap with a|a <;> rw [a.1] <;> assumption
      rw [atO x xp]
      split
      · rcases swap with a|a <;> rw [a.2] <;> assumption
      split
      · exact nc
      next xout => exact (ea _).2 fun e => xout (e.symm ▸ tp)
    intro X _ qx full
    have sj : s ∈ X.image j := Finset.mem_image.mpr ⟨q,qx,js⟩
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp (full hp)
    have zo : z ∉ P := fun m => miss (Finset.mem_image.mpr ⟨z,m,ez⟩)
    have zx := (Finset.mem_insert.mp hz).resolve_left
      (show z ≠ t from fun e => zo (e.symm ▸ tp))
    have rj : r ∈ X.image j := Finset.mem_image.mpr ⟨z,zx,by rw [atO z zo,if_pos ez]⟩
    have qr : q ∈ X.image j ∧ b ∈ X.image j := by
      rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨sj,rj⟩
      · exact ⟨rj,sj⟩
    have pi : P ⊆ insert t (X.image j) := by
      rw [ep]; exact Finset.insert_subset (Finset.mem_insert_of_mem qr.1)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    refine ⟨qr.1,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases op : f x ∈ P
    · exact pi op
    apply Finset.mem_insert_of_mem
    by_cases xp : x ∈ P
    · rcases cov _ (Finset.mem_image_of_mem _ xp) op with e|e
      · rw [e]; exact qr.2
      rcases cc with cq|cx
      · exact (op ((e.trans cq).symm ▸ qp)).elim
      obtain ⟨a,ha,ne⟩ : ∃ a ∈ P, a ≠ p := by
        by_cases qp' : q = p
        · exact ⟨t,tp,by rw [← qp']; exact qt.symm⟩
        · exact ⟨q,qp,qp'⟩
      obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp (full ha)
      have uo : u ∉ P := fun h => cx.2.2 u h (eu.symm ▸ ha)
      have ux := (Finset.mem_insert.mp hu).resolve_left
        (show u ≠ t from fun h => uo (h.symm ▸ tp))
      exact Finset.mem_image.mpr ⟨u,ux,by rw [atO u uo,eu,if_neg ne,if_pos ha,e]⟩
    · have xx := (Finset.mem_insert.mp hx).resolve_left
        (show x ≠ t from fun h => xp (h.symm ▸ tp))
      exact Finset.mem_image.mpr ⟨x,xx,by rw [atO x xp,if_neg (show f x ≠ p from
        fun e => op (e.symm ▸ hp)),if_neg op]⟩
  have gq : g q = q := by simp [g,qp]
  have hq : h q = b := by simp [h,qp]
  have gg := make g q b gq (fun x hx => if_pos hx) (fun x hx => if_neg hx) (.inl ⟨rfl,rfl⟩)
  have hh := make h b q hq (fun x hx => if_pos hx) (fun x hx => if_neg hx) (.inr ⟨rfl,rfl⟩)
  refine ⟨g,h,gg,hh,gq,hq,?_,?_,?_,?_,?_⟩
  · intro x xo e; simp [g,h,xo,e]
  · intro x xo e; simp [g,h,xo,e]
  · intro x xo e; simp [g,xo,e,show f x ≠ p from fun h => e (h.symm ▸ hp)]
  · intro x xo ins hx
    have ne : f x ≠ p := fun e => miss (e ▸ hx)
    rcases cc with eq|ext
    · simp [g,xo,ne,ins,eq]
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp hx
    exact (ext.2.2 z hz (ez.symm ▸ ins)).elim
  · intro ib X qx full
    have px : P ⊆ insert t X := by
      rw [ep];exact Finset.insert_subset (Finset.mem_insert_of_mem qx)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    unfold g
    split
    · exact full qp
    split
    · exact Finset.image_mono f px ib
    split
    · rcases cc with e|e
      · rw [e]; exact full qp
      · exact Finset.image_mono f px e.2.1
    · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx)


-- A map with no external output on P is handled by direct projection.
private lemma projected (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → G g)
    (stay : P.image f ⊆ P) :
    G (fun x => if f x ∈ P then q else f x) := by
  have qp : q ∈ P := by simp [ep]
  have tp : t ∈ P := by simp [ep]
  have inside (x) (hx : x ∈ P) : f x ∈ P := stay (Finset.mem_image_of_mem _ hx)
  apply sim
  · intro x _
    apply (ea _).2
    split
    · exact qt
    next out => exact fun h => out (h.symm ▸ tp)
  intro X _ qx _
  have qj : q ∈ X.image (fun x => if f x ∈ P then q else f x) :=
    Finset.mem_image.mpr ⟨q,qx,if_pos (inside q qp)⟩
  refine ⟨qj,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  by_cases h : f x ∈ P
  · have sub : P ⊆ insert t (X.image (fun x => if f x ∈ P then q else f x)) := by
      rw [ep] at qj ⊢; exact Finset.insert_subset (Finset.mem_insert_of_mem qj)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    exact sub h
  have xx := (Finset.mem_insert.mp hx).resolve_left
    (show x ≠ t from fun e => h (inside x (e.symm ▸ tp)))
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,xx,if_neg h⟩)

private lemma lost (P : Finset α) (f : α → α) (b : α)
    (yes : b ∈ P.image f) (no : b ∉ P) : ∃ p ∈ P, p ∉ P.image f := by
  by_contra! sub
  have e := Finset.eq_of_subset_of_card_le (show P ⊆ P.image f from sub)
    Finset.card_image_le
  exact no (e.symm ▸ yes)

-- Every edge has a representative after projecting its endpoints.
private lemma edge (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → G g)
    (x : α) :
    ∃ g, G g ∧ g (if x ∈ P then q else x) = if f x ∈ P then q else f x := by
  by_cases stay : P.image f ⊆ P
  · refine ⟨_,projected qt ep ea sim stay,?_⟩
    by_cases xp : x ∈ P
    · have qp : q ∈ P := by simp [ep]
      rw [if_pos xp,if_pos (stay (Finset.mem_image_of_mem _ qp)),
        if_pos (stay (Finset.mem_image_of_mem _ xp))]
    · rw [if_neg xp]
  obtain ⟨b,hb,bo⟩ := Finset.not_subset.mp stay
  obtain ⟨p,hp,pm⟩ := lost P f b hb bo
  obtain ⟨g,h,gg,hh,gq,hq,_,_,out,inner,_⟩ := exchange qt ep ea sim p hp pm b bo (.inl hb)
  by_cases xp : x ∈ P
  · rw [if_pos xp]
    by_cases a : f x ∈ P
    · exact ⟨g,gg,by rw [gq,if_pos a]⟩
    obtain ⟨_,j,_,jj,_,jq,_⟩ := exchange qt ep ea sim p hp pm (f x) a
      (.inl (Finset.mem_image_of_mem _ xp))
    exact ⟨j,jj,by rw [jq,if_neg a]⟩
  rw [if_neg xp]
  by_cases a : f x ∈ P
  · rw [if_pos a]
    by_cases z : f x ∈ P.image f
    · exact ⟨g,gg,inner x xp a z⟩
    obtain ⟨_,j,_,jj,_,_,part,_⟩ := exchange qt ep ea sim (f x) a z b bo (.inl hb)
    exact ⟨j,jj,(part x xp rfl).2⟩
  exact ⟨g,gg,by rw [if_neg a]; exact out x xp a⟩

private lemma faithful (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → G g)
    (C : Finset α) (qc : q ∈ C) (cover : P ⊆ (insert t C).image f) :
    ∃ g, G g ∧ g q = q ∧ insert t (C.image g) ⊆ (insert t C).image f := by
  have qp : q ∈ P := by simp [ep]
  have tp : t ∈ P := by simp [ep]
  by_cases stay : P.image f ⊆ P
  · refine ⟨_,projected qt ep ea sim stay,if_pos (stay (Finset.mem_image_of_mem _ qp)),
      Finset.insert_subset (cover tp) ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    split
    · exact cover qp
    · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hx)
  obtain ⟨b,hb,bo⟩ := Finset.not_subset.mp stay
  obtain ⟨p,hp,pm⟩ := lost P f b hb bo
  obtain ⟨g,_,gg,_,gq,_,_,_,_,_,sub⟩ := exchange qt ep ea sim p hp pm b bo (.inl hb)
  exact ⟨g,gg,gq,Finset.insert_subset (cover tp) (sub hb C qc cover)⟩


-- With both endpoints outside P we can realize the edge and fix q.
private lemma external (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → G g)
    (x : α) (xo : x ∉ P) (ho : f x ∉ P) : ∃ g, G g ∧ g q = q ∧ g x = f x := by
  by_cases stay : P.image f ⊆ P
  · have qp : q ∈ P := by simp [ep]
    exact ⟨_,projected qt ep ea sim stay,if_pos (stay (Finset.mem_image_of_mem _ qp)),if_neg ho⟩
  obtain ⟨b,hb,bo⟩ := Finset.not_subset.mp stay
  obtain ⟨p,hp,pm⟩ := lost P f b hb bo
  obtain ⟨g,_,gg,_,gq,_,_,_,out,_⟩ := exchange qt ep ea sim p hp pm b bo (.inl hb)
  exact ⟨g,gg,gq,out x xo ho⟩

-- Minimum rank words define an equivalence relation by equality of
-- all their values. The class through q can only be a singleton.
private lemma separate [Fintype α]
    (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (L W : (α → α) → Prop)
    (sim : ∀ f, L f → ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → W g)
    (exit : ∀ V : Finset α, q ∈ V → ∀ y, y ∉ V → ∃ x ∈ V, ∃ f, L f ∧ f x ∉ V)
    (minimal : (α → α) → Prop)
    (closed : ∀ h, minimal h → ∀ g, W g → minimal (h ∘ g))
    (diff : ∃ z ∈ A, ∃ h, minimal h ∧ h z ≠ h q) :
    ∀ u, u ∉ P → ∃ h, minimal h ∧ h u ≠ h q := by
  classical
  let same := fun x => ∀ h, minimal h → h x = h q
  let V := Finset.univ.filter fun x => x ∈ P ∨ same x
  have pin : P ⊆ V := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl hx⟩
  obtain ⟨z,za,h,hh,ne⟩ := diff
  have zv : z ∉ V := by
    intro hv
    rcases (Finset.mem_filter.mp hv).2 with zp|zs
    · rw [ep,Finset.mem_insert,Finset.mem_singleton] at zp
      exact ne (congrArg h (zp.resolve_right ((ea z).1 za)))
    · exact ne (zs h hh)
  obtain ⟨x,hx,f,hf,no⟩ := exit V (pin (by simp [ep])) z zv
  have out : f x ∉ P := fun hp => no (pin hp)
  have ns : ¬same (f x) := fun a => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr a⟩)
  have xp : x ∈ P := by
    by_contra xo
    have xs := ((Finset.mem_filter.mp hx).2).resolve_left xo
    obtain ⟨g,hg,gq,gx⟩ := external qt ep ea (sim f hf) x xo out
    apply ns
    intro i hi
    have e : i (g x) = i (g q) := xs _ (closed i hi g hg)
    rwa [gx,gq] at e
  have ib := Finset.mem_image_of_mem f xp
  obtain ⟨p,hp,pm⟩ := lost P f (f x) ib out
  obtain ⟨g,j,gg,jj,gq,jq,onp,off,_⟩ := exchange qt ep ea (sim f hf) p hp pm
    (f x) out (.inl ib)
  intro u uo
  by_contra! eq
  apply ns
  intro i hi
  have gi : i (g u) = i (g q) := eq _ (closed i hi g gg)
  rw [gq] at gi
  by_cases a : f u = p
  · rw [← (onp u uo a).1]; exact gi
  have ji : i (j u) = i (j q) := eq _ (closed i hi j jj)
  rw [jq,← off u uo a] at ji
  exact ji.symm.trans gi

-- A minimum image through q must meet every missing preimage class.
-- If not, two bijections onto the same minimum image would disagree
-- only at q.
private lemma covers_pair (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (W : (α → α) → Prop)
    (sim : ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → W g)
    (minimal : (α → α) → Prop)
    (sep : ∀ u, u ∉ P → ∃ h, minimal h ∧ h u ≠ h q)
    (room : ∃ b, b ∉ P)
    (C : Finset α) (qc : q ∈ C) (sub : C ⊆ A)
    (onto : ∀ i, minimal i → ∀ g, W g → C.image (i ∘ g) = A.image i)
    (inj : ∀ i, minimal i → ∀ g, W g → Set.InjOn (i ∘ g) (C : Set α)) :
    P ⊆ (insert t C).image f := by
  intro p hp
  by_contra no
  have pin : P ⊆ insert t C := by
    rw [ep];exact Finset.insert_subset (Finset.mem_insert_of_mem qc)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have miss : p ∉ P.image f := fun h => no (Finset.image_mono f pin h)
  obtain ⟨b,bo,choice⟩ : ∃ b, b ∉ P ∧ (b ∈ P.image f ∨ P.image f ⊆ P) := by
    by_cases stay : P.image f ⊆ P
    · obtain ⟨b,bo⟩ := room
      exact ⟨b,bo,.inr stay⟩
    obtain ⟨b,hb,bo⟩ := Finset.not_subset.mp stay
    exact ⟨b,bo,.inl hb⟩
  obtain ⟨g,j,gg,jj,gq,jq,_,off,_⟩ := exchange qt ep ea sim p hp miss b bo choice
  obtain ⟨i,hi,ne⟩ := sep b bo
  have seen : i q ∈ C.image (i ∘ j) := by
    rw [onto i hi j jj]
    exact Finset.mem_image_of_mem _ (sub qc)
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp seen
  change i (j x) = i q at e
  have xq : x ≠ q := fun h => ne (by rwa [h,jq] at e)
  have xo : x ∉ P := by simp [ep,xq,(ea x).1 (sub hx)]
  have notp : f x ≠ p := fun h => no (Finset.mem_image.mpr ⟨x,Finset.mem_insert_of_mem hx,h⟩)
  exact xq (inj i hi g gg hx qc (show i (g x) = i (g q) by rw [off x xo notp,gq,e]))


-- The monoid W of words of the new machine contains a constant map
-- on A. Otherwise all minimum images through q, expanded by t, generate
-- an invariant family of original sets containing q.
private lemma constant [Fintype α]
    (qt : q ≠ t) (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t)
    (L W : (α → α) → Prop)
    (sim : ∀ f, L f → ∀ g : α → α, (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image f →
        q ∈ X.image g ∧ (insert t X).image f ⊆ insert t (X.image g)) → W g)
    (exit : ∀ V : Finset α, q ∈ V → ∀ y, y ∉ V → ∃ x ∈ V, ∃ f, L f ∧ f x ∉ V)
    (leave : ∀ U : Finset α → Prop, (∃ X, U X) → (∀ X, U X → q ∈ X) →
      (∀ f, L f → ∀ X, U X → U (X.image f)) → False)
    (inside : ∀ g, W g → ∀ x ∈ A, g x ∈ A)
    (mul : ∀ g, W g → ∀ h, W h → W (g ∘ h))
    (trans : ∀ x ∈ A, ∀ y ∈ A, ∃ g, W g ∧ g x = y) :
    ∃ g, W g ∧ ∀ x ∈ A, g x = g q := by
  classical
  have qa : q ∈ A := (ea q).2 qt
  obtain ⟨u,hu,_⟩ := trans q qa q qa
  let pool := Finset.univ.filter W
  have ne : pool.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨m,hm,lo⟩ := Finset.exists_min_image pool (fun g => (A.image g).card) ne
  have wm : W m := (Finset.mem_filter.mp hm).2
  let r := (A.image m).card
  have least (g) (hg : W g) : r ≤ (A.image g).card :=
    lo g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
  let M := fun g => W g ∧ (A.image g).card = r
  have refl : M m := ⟨wm,rfl⟩
  have sub (g) (hg : W g) : A.image g ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact inside g hg x hx
  have pre (h) (hh : M h) (g) (hg : W g) : M (h ∘ g) := by
    refine ⟨mul h hh.1 g hg,le_antisymm ?_ (least _ (mul h hh.1 g hg))⟩
    rw [← Finset.image_image]
    exact (Finset.card_le_card (Finset.image_mono h (sub g hg))).trans hh.2.le
  have post (g) (hg : W g) (h) (hh : M h) : M (g ∘ h) := by
    refine ⟨mul g hg h hh.1,le_antisymm ?_ (least _ (mul g hg h hh.1))⟩
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans hh.2.le
  by_contra! bad
  obtain ⟨z,za,nz⟩ := bad m wm
  have diff : ∃ x ∈ A, ∃ h, M h ∧ h x ≠ h q := ⟨z,za,m,refl,nz⟩
  have sep := separate qt ep ea L W sim exit M pre diff
  have room : ∃ b, b ∉ P := by
    refine ⟨z,?_⟩
    have zq : z ≠ q := fun e => nz (congrArg m e)
    simp [ep,zq,(ea z).1 za]
  let U := fun X : Finset α => ∃ h, M h ∧ q ∈ A.image h ∧ insert t (A.image h) ⊆ X
  apply leave U
  · obtain ⟨g,hg,e⟩ := trans (m q) (inside m wm q qa) q qa
    exact ⟨_,g ∘ m,post _ hg m refl,Finset.mem_image.mpr ⟨q,qa,e⟩,Finset.Subset.refl _⟩
  · rintro X ⟨h,_,qh,s⟩
    exact s (Finset.mem_insert_of_mem qh)
  rintro f hf X ⟨h,hh,qh,s⟩
  let C := A.image h
  have sc : C ⊆ A := sub h hh.1
  have onto (i) (hi : M i) (g) (hg : W g) : C.image (i ∘ g) = A.image i := by
    apply Finset.eq_of_subset_of_card_le
    · rw [← Finset.image_image]
      exact Finset.image_mono i ((Finset.image_mono g sc).trans (sub g hg))
    · unfold C
      rw [Finset.image_image,hi.2]
      exact (post _ (mul i hi.1 g hg) _ hh).2.ge
  have inj (i) (hi : M i) (g) (hg : W g) : Set.InjOn (i ∘ g) (C : Set α) :=
    Finset.card_image_iff.mp (by rw [onto i hi g hg,hi.2];exact hh.2.symm)
  have cover := covers_pair qt ep ea W (sim f hf) M sep room C qh sc onto inj
  obtain ⟨g,hg,gq,subg⟩ := faithful qt ep ea (sim f hf) C qh cover
  have e : A.image (g ∘ h) = C.image g := (Finset.image_image).symm
  refine ⟨g ∘ h,post g hg h hh,?_,?_⟩
  · rw [e];exact Finset.mem_image.mpr ⟨q,qh,gq⟩
  · rw [e];exact subg.trans (Finset.image_mono f s)

end Geometry


section Distance
variable {n k : ℕ}

private lemma act_append {n k : ℕ} (δ : Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p =
      act δ v (act δ u p) := by
  simp [act, List.foldl_append]

private lemma distance_data (δ : Aut n k) (q : Fin n)
    (av : ∃ w : List (Fin k), ∀ x, act δ w x ≠ q) :
    ∃ d : Finset (Fin n) → ℕ,
      (∀ X Y, X ⊆ Y → d X ≤ d Y) ∧
      (∀ X, d X = 0 ↔ q ∉ X) ∧
      (∀ (w : List (Fin k)) X, d X ≤ w.length + d (X.image (act δ w))) ∧
      (∀ X, ∃ w : List (Fin k), w.length = d X ∧ ∀ p ∈ X, act δ w p ≠ q) ∧
      (∀ X, 0 < d X → ∃ a, d X = 1 + d (X.image (fun p => δ p a))) := by
  classical
  have ex (X : Finset (Fin n)) : ∃ l : ℕ, ∃ w : List (Fin k),
      w.length = l ∧ ∀ p ∈ X, act δ w p ≠ q := by
    obtain ⟨u,h⟩ := av
    exact ⟨_,u,rfl,fun p _ => h p⟩
  let d := fun X => Nat.find (ex X)
  have realize (X) : ∃ w : List (Fin k), w.length = d X ∧ ∀ p ∈ X, act δ w p ≠ q :=
    Nat.find_spec (ex X)
  have shortest (X) (w : List (Fin k)) (h : ∀ p ∈ X, act δ w p ≠ q) :
      d X ≤ w.length := Nat.find_min' (ex X) ⟨w,rfl,h⟩
  have cost (w : List (Fin k)) (X) : d X ≤ w.length + d (X.image (act δ w)) := by
    obtain ⟨v,l,hv⟩ := realize (X.image (act δ w))
    rw [← l,← List.length_append]
    apply shortest
    intro p hp
    rw [act_append]
    exact hv _ (Finset.mem_image_of_mem _ hp)
  refine ⟨d,?_,?_,cost,realize,?_⟩
  · intro X Y h
    obtain ⟨w,l,hw⟩ := realize Y
    exact (shortest X w (fun p hp => hw p (h hp))).trans l.le
  · intro X
    constructor
    · intro h hx
      obtain ⟨w,l,hw⟩ := realize X
      have e : w = [] := List.length_eq_zero_iff.mp (l.trans h)
      subst w
      exact hw q hx rfl
    · intro h
      exact Nat.eq_zero_of_le_zero (shortest X [] (fun p hp he =>
        h ((show p = q from he) ▸ hp)))
  · intro X pos
    obtain ⟨w,l,hw⟩ := realize X
    cases w with
    | nil => simp at l; omega
    | cons a w =>
      refine ⟨a,le_antisymm (cost [a] X) ?_⟩
      have h : d (X.image (fun p => δ p a)) ≤ w.length := by
        apply shortest
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact hw p hp
      rw [List.length_cons] at l
      omega

end Distance

-- Coordinate change: take the full finite set of simulation maps
-- as alphabet and transport A to Fin n.
private lemma transfer {n k₀ R B : ℕ} (δ₀ : Aut (n+1) k₀) (hs : Strong δ₀)
    (q t : Fin (n+1)) (qt : q ≠ t)
    (av : ∃ w : List (Fin k₀), ∀ x, act δ₀ w x ≠ q)
     (P A : Finset (Fin (n+1)))
    (ep : P = {q,t}) (ea : ∀ x, x ∈ A ↔ x ≠ t) (ca : A.card = n)
    (D : Finset (Fin (n+1)) → ℕ)
    (zero : ∀ X, q ∉ X → D X = 0)
    (good : (Fin (n+1) → Fin (n+1)) → Prop)
    (into : ∀ f, good f → ∀ x ∈ A, f x ∈ A)
    (step : ∀ f, good f → ∀ X ⊆ A, D X ≤ D (X.image f) + 1)
    (rank : ∀ f, good f → R ≤ (A.image f).card)
    (sim : ∀ a, ∀ g : Fin (n+1) → Fin (n+1), (∀ x ∈ A, g x ∈ A) →
      (∀ X ⊆ A, q ∈ X → P ⊆ (insert t X).image (fun x => δ₀ x a) →
        q ∈ X.image g ∧ (insert t X).image (fun x => δ₀ x a) ⊆ insert t (X.image g)) → good g)
    (known : ∀ (k : ℕ) (δ : Aut n k), Strong δ → (∃ w, Reset δ w) →
      (∀ a, R ≤ (Finset.univ.image (fun p => δ p a)).card) →
      ∀ r, ∃ w : List (Fin k), w.length ≤ B ∧ ∀ p, act δ w p ≠ r) :
    D A ≤ B := by
  classical
  have qa : q ∈ A := (ea q).2 qt
  let e := Fintype.equivFinOfCardEq (show Fintype.card (↥A) = n by simp [ca])
  let j := fun x : Fin n => (e.symm x).val
  have inj : Function.Injective j := fun _ _ h => e.symm.injective (Subtype.ext h)
  have inside (x) : j x ∈ A := (e.symm x).property
  have sub (X : Finset (Fin n)) : X.image j ⊆ A := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact inside x
  have eq : Finset.univ.image j = A := Finset.eq_of_subset_of_card_le (sub _)
    (by rw [Finset.card_image_of_injective _ inj]; simp [ca])
  obtain ⟨r,_,jr⟩ := Finset.mem_image.mp (eq.symm ▸ qa : q ∈ Finset.univ.image j)
  let _ : Nonempty (Fin n) := ⟨r⟩
  let k := Fintype.card {f // good f}
  let enc : {f // good f} ≃ Fin k := Fintype.equivFin _
  let g := fun a : Fin k => (enc.symm a).val
  have hg (a) : good (g a) := (enc.symm a).property
  let δ : Aut n k := fun x a => Function.invFun j (g a (j x))
  have left (a) (x) : j (δ x a) = g a (j x) := by
    have h := into (g a) (hg a) (j x) (inside x)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (eq.symm ▸ h : g a (j x) ∈ Finset.univ.image j)
    exact Function.invFun_eq ⟨i,hi⟩
  have commute (a) (X : Finset (Fin n)) :
      (X.image (fun x => δ x a)).image j = (X.image j).image (g a) := by
    rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr fun x _ => left a x
  let π := fun x => if x ∈ P then q else x
  have pi (x) : π (j x) = j x := by
    unfold π
    split
    next h =>
      rw [ep,Finset.mem_insert,Finset.mem_singleton] at h
      exact (h.resolve_right ((ea _).1 (inside x))).symm
    · rfl
  have path (v : List (Fin k₀)) (x) (i : Fin n) (e : j i = π x) :
      ∃ w : List (Fin k), j (act δ w i) = π (act δ₀ v x) := by
    induction v generalizing x i with
    | nil => exact ⟨[],e⟩
    | cons a v ih =>
      obtain ⟨f,hf,fx⟩ := edge qt ep ea (sim a) x
      let b := enc ⟨f,hf⟩
      have fb : g b = f := by simp [g,b]
      have e' : j (δ i b) = π (δ₀ x a) := by rw [left,fb,e]; exact fx
      obtain ⟨w,hw⟩ := ih _ _ e'
      exact ⟨b :: w,hw⟩
  have strong : Strong δ := by
    intro x y
    obtain ⟨v,hv⟩ := hs (j x) (j y)
    obtain ⟨w,hw⟩ := path v (j x) x (pi x).symm
    rw [hv,pi] at hw
    exact ⟨w,inj hw⟩
  let L := fun f : Fin (n+1) → Fin (n+1) => ∃ a, f = fun x => δ₀ x a
  let W := fun f : Fin (n+1) → Fin (n+1) =>
    ∃ w : List (Fin k), ∀ x, j (act δ w x) = f (j x)
  have extend (w : List (Fin k)) : ∃ h, W h ∧ ∀ x, j (act δ w x) = h (j x) := by
    let h := fun z => j (act δ w (Function.invFun j z))
    have e (x) : j (act δ w x) = h (j x) := by
      unfold h
      rw [Function.leftInverse_invFun inj x]
    exact ⟨h,⟨w,e⟩,e⟩
  have lift (f) (hf : good f) : W f := by
    let a := enc ⟨f,hf⟩
    have e : g a = f := by simp [g,a]
    exact ⟨[a],fun x => (left a x).trans (by rw [e])⟩
  have src (z) (hz : z ∈ A) : ∃ x, j x = z := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp (eq.symm ▸ hz : z ∈ Finset.univ.image j)
    exact ⟨x,e⟩
  have reset : ∃ w, Reset δ w := by
    have c : ∃ h, W h ∧ ∀ x ∈ A, h x = h q := by
      apply constant qt ep ea L W
      · rintro _ ⟨a,rfl⟩ f u v
        exact lift f (sim a f u v)
      · intro V qv y out
        by_contra! inv
        have fix (v : List (Fin k₀)) (x) (hx : x ∈ V) : act δ₀ v x ∈ V := by
          induction v generalizing x with
          | nil => exact hx
          | cons a v ih => exact ih _ (inv x hx _ ⟨a,rfl⟩)
        obtain ⟨v,hv⟩ := hs q y
        exact out (hv ▸ fix v q qv)
      · intro U ne through closed
        have fix (v : List (Fin k₀)) (X) (hx : U X) : U (X.image (act δ₀ v)) := by
          induction v generalizing X with
          | nil =>
            change U (X.image id)
            rwa [Finset.image_id]
          | cons a v ih =>
            have h := ih _ (closed _ ⟨a,rfl⟩ X hx)
            rw [Finset.image_image] at h
            exact h
        obtain ⟨X,hX⟩ := ne
        obtain ⟨v,hv⟩ := av
        obtain ⟨x,_,ex⟩ := Finset.mem_image.mp (through _ (fix v X hX))
        exact hv x ex
      · rintro f ⟨w,hw⟩ z hz
        obtain ⟨x,rfl⟩ := src z hz
        rw [← hw];exact inside _
      · rintro f ⟨w,hw⟩ h ⟨v,hv⟩
        refine ⟨v ++ w,fun x => ?_⟩
        rw [act_append,hw,hv];rfl
      · intro x hx y hy
        obtain ⟨i,rfl⟩ := src x hx
        obtain ⟨l,rfl⟩ := src y hy
        obtain ⟨w,hw⟩ := strong i l
        obtain ⟨h,hh,acth⟩ := extend w
        exact ⟨h,hh,by rw [← acth,hw]⟩
    obtain ⟨h,⟨w,hw⟩,same⟩ := c
    refine ⟨w,act δ w r,fun x => inj ?_⟩
    rw [hw,hw,jr]; exact same _ (inside x)
  have rk (a) : R ≤ (Finset.univ.image (fun p => δ p a)).card := by
    have c := commute a Finset.univ
    rw [eq] at c
    have h := rank _ (hg a)
    rw [← c,Finset.card_image_of_injective _ inj] at h
    exact h
  obtain ⟨w,len,hw⟩ := known k δ strong reset rk r
  have bound (v : List (Fin k)) (X : Finset (Fin n)) (out : ∀ p ∈ X, act δ v p ≠ r) :
      D (X.image j) ≤ v.length := by
    induction v generalizing X with
    | nil =>
      apply Nat.le_of_eq
      apply zero
      intro mem
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp mem
      exact out p hp (inj (he.trans jr.symm))
    | cons a v ih =>
      have u := ih (X.image (fun x => δ x a)) (by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        exact out p hp)
      rw [commute] at u
      exact (step _ (hg a) _ (sub X)).trans (Nat.add_le_add_right u 1)
  rw [← eq]
  exact (bound w _ (fun p _ => hw p)).trans len


-- Arbitrary word length, arbitrary rank floor: the estimate for the
-- smaller strongly connected synchronizing machine costs just u.length.
theorem shrink {n k R B : ℕ} (δ : Aut (n+1) k) (hs : Strong δ)
    (rank : ∀ a, R + 1 ≤ (Finset.univ.image (fun x => δ x a)).card)
    (q : Fin (n+1)) (av : ∃ w : List (Fin k), ∀ x, act δ w x ≠ q)
    (u : List (Fin k)) (moves : act δ u q ≠ q)
    (one : (Finset.univ.filter fun x => act δ u x = q).card = 1)
    (pos : 1 ≤ B)
    (known : ∀ (l : ℕ) (σ : Aut n l), Strong σ → (∃ w, Reset σ w) →
      (∀ a, R ≤ (Finset.univ.image (fun p => σ p a)).card) →
      ∀ r, ∃ w : List (Fin l), w.length ≤ B ∧ ∀ p, act σ w p ≠ r) :
    ∃ w : List (Fin k), w.length ≤ B + u.length ∧ ∀ x, act δ w x ≠ q := by
  classical
  obtain ⟨d,mono,zero,cost,realize,_⟩ := distance_data δ q av
  obtain ⟨w,len,avoid⟩ := realize Finset.univ
  suffices small : d Finset.univ ≤ B + u.length from
    ⟨w,len.le.trans small,fun x => avoid x (Finset.mem_univ _)⟩
  by_contra! big
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
  have qt : q ≠ t := by
    intro e
    exact moves (Finset.mem_filter.mp (show q ∈ Finset.univ.filter (fun x => act δ u x = q)
      by rw [ht]; simp [e])).2
  let P : Finset (Fin (n+1)) := {q,t}
  let A := (Finset.univ : Finset (Fin (n+1))).erase t
  have ca : A.card = n := by simp [A]
  have qa : q ∈ A := by simp [A,qt]
  have whole : insert t A = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have core (X) (h : u.length < d X) : P ⊆ X := by
    have qx : q ∈ X := by
      by_contra no
      have := (zero _).2 no
      omega
    have hit : q ∈ X.image (act δ u) := by
      by_contra no
      have := (zero _).2 no
      have := cost u X
      omega
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hit
    have xt : x = t := Finset.mem_singleton.mp (ht ▸
      (show x ∈ Finset.univ.filter (fun x => act δ u x = q) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
    exact Finset.insert_subset qx (Finset.singleton_subset_iff.mpr (xt ▸ hx))
  let D := fun X : Finset (Fin (n+1)) => if q ∈ X then d (insert t X) - u.length else 0
  let good := fun g : Fin (n+1) → Fin (n+1) =>
    (∀ x ∈ A, g x ∈ A) ∧ ∃ a, ∀ X ⊆ A, q ∈ X →
      P ⊆ (insert t X).image (fun x => δ x a) →
        q ∈ X.image g ∧ (insert t X).image (fun x => δ x a) ⊆ insert t (X.image g)
  have valid (a : Fin k) (X) : d X ≤ 1 + d (X.image (fun x => δ x a)) := cost [a] X
  have steps (g) (hg : good g) (X) (sx : X ⊆ A) : D X ≤ D (X.image g) + 1 := by
    obtain ⟨_,a,sim⟩ := hg
    have h1 := valid a (insert t X)
    by_cases hq : q ∈ X
    · by_cases cover : P ⊆ (insert t X).image (fun x => δ x a)
      · obtain ⟨qg,inc⟩ := sim X sx hq cover
        have h2 := mono _ _ inc
        unfold D
        rw [if_pos hq,if_pos qg]
        omega
      · have h0 : d ((insert t X).image (fun x => δ x a)) ≤ u.length :=
          le_of_not_gt fun h => cover (core _ h)
        unfold D
        rw [if_pos hq]
        omega
    · simp [D,hq]
  have rk (g) (hg : good g) : R ≤ (A.image g).card := by
    obtain ⟨_,a,sim⟩ := hg
    have inc : P ⊆ (insert t A).image (fun x => δ x a) := by
      rw [whole]
      exact core _ (by have := valid a Finset.univ; omega)
    have h := Finset.card_le_card (sim A (Finset.Subset.refl _) qa inc).2
    rw [whole] at h
    have := rank a
    have := Finset.card_insert_le t (A.image g)
    omega
  have sm := transfer δ hs q t qt av P A rfl (by simp [A]) ca D
    (fun X hx => by simp [D,hx]) good (fun _ h => h.1) steps rk
    (fun a g into sim => ⟨into,a,sim⟩) known
  unfold D at sm
  rw [if_pos qa,whole] at sm
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26144a815adc0b5bb15f09855acdff3d6979ccf8/reductions/sync-avoiding-word-2n-2.R1.H1.R1.lean (via LTS Wiki, @qixingyiguan)
lemma joinWords {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

lemma shortest {α : Type} (P : List α → Prop) (h : ∃ w, P w) :
    ∃ w, P w ∧ ∀ v, P v → w.length ≤ v.length := by
  classical
  obtain ⟨u, hu⟩ := h
  have ex : ∃ d : ℕ, ∃ w, P w ∧ w.length = d := ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec ex
  exact ⟨w, hw, fun v hv => he.le.trans (Nat.find_min' ex ⟨v, hv, rfl⟩)⟩

lemma collectStates {n k : ℕ} (δ : Aut n k) (o : Fin n)
    (pairs : ∀ x y, ∃ w, act δ w x = o ∧ act δ w y = o)
    (S : Finset (Fin n)) : ∃ w, ∀ x ∈ S, act δ w x = o := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert x S _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv, ho⟩ := pairs (act δ u x) o
    refine ⟨u ++ v, fun y hy => ?_⟩
    rw [joinWords]
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hv
    · rw [hu y h]; exact ho

lemma trim {n k : ℕ} (δ : Aut n k) (o : Fin n) (pad : Fin k)
    (hs : Strong δ) (hr : ∃ w, Reset δ w) :
    ∃ f : Fin (n * n) → Fin k,
      Strong (fun p i => δ p (f i)) ∧ ∃ w, Reset (fun p i => δ p (f i)) w := by
  classical
  obtain ⟨u, r, hu⟩ := hr
  obtain ⟨v, hv⟩ := hs r o
  have allRoot (p : Fin n) : act δ (u ++ v) p = o := by
    rw [joinWords, hu p, hv]
  -- Each selected letter reduces the length of any witness for this pair.
  have chooseIn (x y : Fin n) : ∃ a : Fin k, ∀ w : List (Fin k),
      act δ w x = o → act δ w y = o →
      (x = o ∧ y = o) ∨ ∃ t : List (Fin k), t.length < w.length ∧
        act δ t (δ x a) = o ∧ act δ t (δ y a) = o := by
    obtain ⟨z, hz, hm⟩ := shortest (fun z => act δ z x = o ∧ act δ z y = o)
      ⟨u ++ v, allRoot x, allRoot y⟩
    cases z with
    | nil => exact ⟨pad, fun _ _ _ => Or.inl hz⟩
    | cons a t =>
      refine ⟨a, fun w hx hy => Or.inr ⟨t, ?_, hz⟩⟩
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (hm w ⟨hx, hy⟩)
  have chooseOut (y : Fin n) : ∃ a : Fin k, ∀ w : List (Fin k),
      act δ w o = y → y = o ∨ ∃ t : List (Fin k),
        t.length < w.length ∧ δ (act δ t o) a = y := by
    obtain ⟨z, hz, hm⟩ := shortest (fun z => act δ z o = y) (hs o y)
    induction z using List.reverseRecOn with
    | nil => exact ⟨pad, fun _ _ => Or.inl hz.symm⟩
    | append_singleton t a _ =>
      refine ⟨a, fun w hw => Or.inr ⟨t, ?_, ?_⟩⟩
      · have h := hm w hw
        rw [List.length_append, List.length_singleton] at h
        exact h
      · rw [joinWords] at hz
        exact hz
  choose first hfirst using chooseIn
  choose last hlast using chooseOut
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  -- The (y,o) slots for y ≠ o are free: the reversed pair (o,y) suffices.
  let f : Fin (n * n) → Fin k := fun i =>
    if (e.symm i).2 = o ∧ (e.symm i).1 ≠ o then last (e.symm i).1
    else first (e.symm i).1 (e.symm i).2
  let D : Aut n (n * n) := fun p i => δ p (f i)
  have step (x y : Fin n) (w : List (Fin k)) (hx : act δ w x = o) (hy : act δ w y = o) :
      (x = o ∧ y = o) ∨ ∃ i : Fin (n * n), ∃ t : List (Fin k),
        t.length < w.length ∧ act δ t (D x i) = o ∧ act δ t (D y i) = o := by
    by_cases h : y = o ∧ x ≠ o
    · rcases hfirst y x w hy hx with hb | ⟨t, ht, hty, htx⟩
      · exact Or.inl hb.symm
      · have he : f (e (y,x)) = first y x := by simp [f, h.2]
        refine Or.inr ⟨e (y,x), t, ht, ?_⟩
        simp only [D, he]
        exact ⟨htx, hty⟩
    · rcases hfirst x y w hx hy with hb | ⟨t, ht, htx, hty⟩
      · exact Or.inl hb
      · have he : f (e (x,y)) = first x y := by simp only [f, Equiv.symm_apply_apply, if_neg h]
        refine Or.inr ⟨e (x,y), t, ht, ?_⟩
        simp only [D, he]
        exact ⟨htx, hty⟩
  have inward (d : ℕ) : ∀ x y (w : List (Fin k)), w.length = d →
      act δ w x = o → act δ w y = o → ∃ z, act D z x = o ∧ act D z y = o := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x y w hd hx hy
      rcases step x y w hx hy with h | ⟨i, t, ht, htx, hty⟩
      · exact ⟨[], h⟩
      · obtain ⟨z, hz⟩ := ih t.length (ht.trans_le hd.le) _ _ t rfl htx hty
        exact ⟨i :: z, hz⟩
  have outward (d : ℕ) : ∀ y (w : List (Fin k)), w.length = d →
      act δ w o = y → ∃ z, act D z o = y := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro y w hd hw
      rcases hlast y w hw with h | ⟨t, ht, hty⟩
      · exact ⟨[], h.symm⟩
      · by_cases h : y = o
        · exact ⟨[], h.symm⟩
        obtain ⟨z, hz⟩ := ih t.length (ht.trans_le hd.le) _ t rfl rfl
        have he : f (e (y,o)) = last y := by simp [f, h]
        refine ⟨z ++ [e (y,o)], ?_⟩
        rw [joinWords, hz]
        change δ (act δ t o) (f (e (y,o))) = y
        rw [he, hty]
  obtain ⟨b, hb⟩ := collectStates D o
    (fun x y => inward _ x y (u ++ v) rfl (allRoot x) (allRoot y)) Finset.univ
  refine ⟨f, ?_, b, o, fun p => hb p (Finset.mem_univ p)⟩
  intro x y
  obtain ⟨w, hw⟩ := hs o y
  obtain ⟨z, hz⟩ := outward _ y w rfl hw
  change ∃ t, act D t x = y
  exact ⟨b ++ z, by rw [joinWords, hb x (Finset.mem_univ x), hz]⟩

lemma translate {n k l : ℕ} (δ : Aut n k) (f : Fin l → Fin k) (w : List (Fin l)) (p : Fin n) :
    act δ (w.map f) p = act (fun x a => δ x (f a)) w p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (δ p (f a))


-- The two boundary cases in which a short singleton fibre occurs.
def H1 : Prop :=
  ∀ δ : Aut 8 64, Strong δ → (∃ w, Reset δ w) →
    (∀ a, 5 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    ∀ q, (∃ u : List (Fin 64), u.length ≤ 2 ∧ act δ u q ≠ q ∧
      (Finset.univ.filter fun x => act δ u x = q).card = 1) →
    ∃ w : List (Fin 64), w.length ≤ 14 ∧ ∀ p, act δ w p ≠ q

def H2 : Prop :=
  ∀ (n : ℕ) (δ : Aut n (n*n)), 9 ≤ n → Strong δ → (∃ w, Reset δ w) →
    (∀ a, 5 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    (∃ a, (Finset.univ.image (fun p => δ p a)).card = 5) →
    ∀ q, (∃ u : List (Fin (n*n)), u.length ≤ 2 ∧ act δ u q ≠ q ∧
      (Finset.univ.filter fun x => act δ u x = q).card = 1) →
    ∃ w : List (Fin (n*n)), w.length ≤ 2*n-2 ∧ ∀ p, act δ w p ≠ q

-- Every one- or two-letter word moving q has at least two preimages of q.
def H3 : Prop :=
  ∀ (n : ℕ) (δ : Aut n (n*n)), 8 ≤ n → Strong δ → (∃ w, Reset δ w) →
    (∀ a, 5 ≤ (Finset.univ.image (fun p => δ p a)).card) →
    ∀ q, (∀ u : List (Fin (n*n)), u.length ≤ 2 → act δ u q ≠ q →
      2 ≤ (Finset.univ.filter fun x => act δ u x = q).card) →
    ∃ w : List (Fin (n*n)), w.length ≤ 2*n-2 ∧ ∀ p, act δ w p ≠ q

theorem main : H1 → H2 → H3 → OMA.R_sync_avoiding_word_2n_2_R1.H3 := by
  classical
  intro base five two n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k δ hn hs hr rank q
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have ne : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have pad : Nonempty (Fin k) := by
      obtain ⟨w,hw⟩ := hs a b
      cases w with
      | nil => exact (ne hw).elim
      | cons c _ => exact ⟨c⟩
    obtain ⟨f,connected,sync⟩ := trim δ q (Classical.choice pad) hs hr
    let D : Aut n (n*n) := fun x i => δ x (f i)
    have rk (i) : 5 ≤ (Finset.univ.image (fun x => D x i)).card := rank (f i)
    have want : ∃ w : List (Fin (n*n)), w.length ≤ 2*n-2 ∧ ∀ p, act D w p ≠ q := by
      by_cases short : ∃ u : List (Fin (n*n)), u.length ≤ 2 ∧ act D u q ≠ q ∧
          (Finset.univ.filter fun x => act D u x = q).card = 1
      · by_cases eq : n = 8
        · subst n
          exact base D connected sync rk q short
        by_cases low : ∃ i, (Finset.univ.image (fun x => D x i)).card = 5
        · exact five n D (by omega) connected sync rk low q short
        have large (i) : 5 + 1 ≤ (Finset.univ.image (fun x => D x i)).card := by
          have h : (Finset.univ.image (fun x => D x i)).card ≠ 5 := fun e => low ⟨i,e⟩
          have := rk i
          omega
        have av : ∃ w : List (Fin (n*n)), ∀ x, act D w x ≠ q := by
          obtain ⟨w,z,hz⟩ := sync
          obtain ⟨y,yn⟩ : ∃ y, y ≠ q := by
            by_cases e : a = q
            · exact ⟨b,by rw [← e];exact ne.symm⟩
            · exact ⟨a,e⟩
          obtain ⟨v,hv⟩ := connected z y
          refine ⟨w ++ v,fun x => ?_⟩
          rw [joinWords,hz,hv]
          exact yn
        obtain ⟨u,l,mv,one⟩ := short
        cases n with
        | zero => omega
        | succ m =>
          have lower := fun (j : ℕ) (σ : Aut m j) => ih m (by omega) j σ (by omega)
          obtain ⟨w,len,out⟩ := shrink (R := 5) (B := 2*m-2) D connected large q av
            u mv one (by omega) lower
          exact ⟨w,by omega,out⟩
      by_cases miss : ∃ w : List (Fin (n*n)), w.length ≤ 2 ∧ ∀ p, act D w p ≠ q
      · obtain ⟨w,l,h⟩ := miss
        exact ⟨w,by omega,h⟩
      refine two n D hn connected sync rk q ?_
      intro u l mv
      have pos : 0 < (Finset.univ.filter fun x => act D u x = q).card := by
        apply Finset.card_pos.mpr
        by_contra none
        exact miss ⟨u,l,fun p h => none ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩⟩
      have no : (Finset.univ.filter fun x => act D u x = q).card ≠ 1 :=
        fun e => short ⟨u,l,mv,e⟩
      omega
    obtain ⟨w,hw,out⟩ := want
    refine ⟨w.map f,by simpa only [List.length_map] using hw,fun x => ?_⟩
    rw [translate]
    exact out x

end OMA.R_sync_avoiding_word_2n_2_R1_H3_R1
