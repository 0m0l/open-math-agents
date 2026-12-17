import OMAStatements.S_mo_496565
import Mathlib

-- Problem: mo-496565
-- Upstream: https://mathoverflow.net/questions/496565
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_496565 Monoid Monoid.PushoutI
namespace OMA.Aux_mo_496565

variable {A : Type} [Group A] {L : Bool → Subgroup A} {B : Subgroup A}

inductive Form (L : Bool → Subgroup A) (B : Subgroup A) : Bool → A → Prop
| single {i x} : x ∈ L i → x ∉ B → Form L B i x
| step {i x y} : x ∈ L i → x ∉ B → Form L B (!i) y → Form L B i (x*y)

def Good (L : Bool → Subgroup A) (B : Subgroup A) (x : A) :=
  x ∈ B ∨ ∃ i, Form L B i x

lemma absorb (sub : ∀ i, B ≤ L i) {b x : A} (hb : b ∈ B) {i}
    (h : Form L B i x) : Form L B i (b*x) := by
  have hn : ∀ y, y ∉ B → b*y ∉ B := fun y hy he =>
    hy (by simpa using B.mul_mem (B.inv_mem hb) he)
  cases h with
  | single hx h => exact .single ((L _).mul_mem (sub _ hb) hx) (hn _ h)
  | step hx h ht =>
    rw [← mul_assoc]
    exact .step ((L _).mul_mem (sub _ hb) hx) (hn _ h) ht

lemma prepend (sub : ∀ i, B ≤ L i) {i} {a x : A} (ha : a ∈ L i)
    (hx : Good L B x) : Good L B (a*x) := by
  have single : ∀ y ∈ L i, Good L B y := by
    intro y hy
    by_cases h : y ∈ B
    · exact .inl h
    · exact .inr ⟨i, .single hy h⟩
  have step : ∀ y ∈ L i, ∀ z, Form L B (!i) z → Good L B (y*z) := by
    intro y hy z hz
    by_cases h : y ∈ B
    · exact .inr ⟨_, absorb sub h hz⟩
    · exact .inr ⟨i, .step hy h hz⟩
  rcases hx with h | ⟨j,h⟩
  · exact single _ ((L i).mul_mem ha (sub i h))
  by_cases e : j = i
  · subst j
    cases h with
    | single h _ => exact single _ ((L i).mul_mem ha h)
    | step h _ ht =>
      rw [← mul_assoc]
      exact step _ ((L i).mul_mem ha h) _ ht
  · have : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    exact step _ ha _ h

variable {D : Bool → Type} [∀ i, Group (D i)] {C : Type} [Group C]
    {φ : ∀ i, C →* D i}

def R (φ : ∀ i, C →* D i) (i : Bool) (x : PushoutI φ) :=
  ∃ l : List (Σ j, D j), (∀ g ∈ l, g.2 ∉ (φ g.1).range) ∧
    ((!i) :: (l.map Sigma.fst ++ [!i])).IsChain (· ≠ ·) ∧
    (l.map fun g => of (φ := φ) g.1 g.2).prod = x

lemma outside (inj : ∀ i, Function.Injective (φ i)) {i x} (h : R φ i x) :
    x ∉ (base φ).range := by
  rintro hx
  obtain ⟨l,hl,hc,rfl⟩ := h
  have hc' := (List.isChain_append.mp (show
      (( (!i) :: l.map Sigma.fst) ++ [!i]).IsChain (· ≠ ·) from hc)).1.tail
  let w : CoprodI.Word D := ⟨l, fun g hg he => hl g hg (he ▸ one_mem _),
    by simpa [List.isChain_map] using hc'⟩
  have hr : Reduced φ w := hl
  have he := hr.eq_empty_of_mem_range inj (by
    simpa only [CoprodI.Word.prod, w, map_list_prod, List.map_map, Function.comp_def, ofCoprodI_of] using hx)
  have he' : l = [] := congrArg CoprodI.Word.toList he
  simp [he'] at hc

lemma wrap {i : Bool} (a : D i) (ha : a ∉ (φ i).range) {x}
    (h : R φ (!i) x) : R φ i (of i a * x * (of i a)⁻¹) := by
  obtain ⟨l,hl,hc,rfl⟩ := h
  refine ⟨⟨i,a⟩ :: (l ++ [⟨i,a⁻¹⟩]), ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | hg | rfl
    · exact ha
    · exact hl _ hg
    · exact fun he => ha (inv_mem_iff.mp he)
  · simp only [Bool.not_not] at hc
    simp only [List.map_cons, List.map_append, List.map_nil, List.cons_append, List.isChain_cons_cons]
    refine ⟨by simp, ?_⟩
    apply (List.isChain_append (l₁ := i :: (l.map Sigma.fst ++ [i])) (l₂ := [!i])).mpr
    exact ⟨hc, by simp, by rw [← List.cons_append, List.getLast?_append]; simp⟩
  · simp [mul_assoc]

lemma reduce (sub : ∀ i, B ≤ L i)
    (mal : ∀ a ∈ L false, a ∉ B → ∀ x ∈ B, x ≠ 1 → a*x*a⁻¹ ∉ B)
    (P : Bool → A → Prop)
    (start : ∀ i a, a ∈ L i → a ∉ B → P i a)
    (extend : ∀ i a, a ∈ L i → a ∉ B → ∀ y, P (!i) y → P i (a*y*a⁻¹))
    {x : A} (hx : x ∈ B) (hn : x ≠ 1) {i w} (hw : Form L B i w) :
    P i (w*x*w⁻¹) ∨ (i = true ∧ w ∈ L true ∧ w*x*w⁻¹ ∈ B) := by
  have aux : ∀ j a, a ∈ L j → a ∉ B → ∀ y ∈ B, y ≠ 1 →
      P j (a*y*a⁻¹) ∨ (j = true ∧ a ∈ L true ∧ a*y*a⁻¹ ∈ B) := by
    intro j a ha hb y hy hne
    by_cases h : a*y*a⁻¹ ∈ B
    · cases j
      · exact (mal a ha hb y hy hne h).elim
      · exact .inr ⟨rfl,ha,h⟩
    exact .inl (start _ _ ((L j).mul_mem ((L j).mul_mem ha (sub _ hy)) ((L j).inv_mem ha)) h)
  induction hw with
  | single ha hb => exact aux _ _ ha hb _ hx hn
  | @step i a w ha hb _ ih =>
    rw [show a*w*x*(a*w)⁻¹ = a*(w*x*w⁻¹)*a⁻¹ by group]
    rcases ih with h | ⟨e,_,h⟩
    · exact .inl (extend _ _ ha hb _ h)
    have hne : w*x*w⁻¹ ≠ 1 := fun he => hn (by
      calc
        x = w⁻¹*(w*x*w⁻¹)*w := by group
        _ = 1 := by rw [he]; group)
    exact .inl ((aux _ _ ha hb _ h hne).resolve_right (fun k => by simp [k.1] at e))

variable {G H : Type} [Group G] [Group H] (u : C →* G) (v : C →* H)

lemma agree (c : C) : amalgamInl u v (u c) = amalgamInr u v (v c) := by
  apply mul_inv_eq_one.mp
  unfold amalgamInl amalgamInr
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨c,rfl⟩)

def Fam (G H : Type) : Bool → Type
  | false => G
  | true => H

instance famGroup : ∀ i, Group (Fam G H i)
  | false => ‹Group G›
  | true => ‹Group H›

def incl : ∀ i, C →* Fam G H i
  | false => u
  | true => v

def emb : ∀ i, Fam G H i →* AmalgamProd u v
  | false => amalgamInl u v
  | true => amalgamInr u v

def proj : AmalgamProd u v →* PushoutI (incl u v) :=
  QuotientGroup.lift _ (Coprod.lift (of (φ := incl u v) false : G →* PushoutI (incl u v)) (of (φ := incl u v) true : H →* PushoutI (incl u v))) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv]
    apply mul_inv_eq_one.mpr
    let l : G →* PushoutI (incl u v) := of (φ := incl u v) false
    let r : H →* PushoutI (incl u v) := of (φ := incl u v) true
    exact (Coprod.lift_apply_inl l r (u c)).trans (((of_apply_eq_base (incl u v) false c).trans
      (of_apply_eq_base (incl u v) true c).symm).trans (Coprod.lift_apply_inr l r (v c)).symm))

lemma pe (i) (a : Fam G H i) : proj u v (emb u v i a) = of i a := by
  cases i
  · exact Coprod.lift_apply_inl (of (φ := incl u v) false) (of (φ := incl u v) true) a
  · exact Coprod.lift_apply_inr (of (φ := incl u v) false) (of (φ := incl u v) true) a

lemma common (i c) : emb u v i (incl u v i c) = amalgamInl u v (u c) := by
  cases i
  · rfl
  · exact (agree u v c).symm

lemma sub (i) : amalgamSubgroup u v ≤ (emb u v i).range := by
  rintro _ ⟨c,rfl⟩
  exact ⟨_,common u v i c⟩

lemma allGood (w : AmalgamProd u v) :
    Good (fun i => (emb u v i).range) (amalgamSubgroup u v) w := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (amalgamRel u v) w
  induction a using Coprod.induction_on' with
  | one => rw [map_one]; exact .inl (one_mem _)
  | inl_mul g a ih =>
    rw [map_mul]
    exact prepend (sub u v) (i := false) ⟨g,rfl⟩ ih
  | inr_mul g a ih =>
    rw [map_mul]
    exact prepend (sub u v) (i := true) ⟨g,rfl⟩ ih

variable {u v} (hu : Function.Injective u) (hv : Function.Injective v)
include hu hv

lemma inj : ∀ i, Function.Injective (incl u v i) := by
  intro i
  cases i
  · exact hu
  · exact hv

lemma ei (i) : Function.Injective (emb u v i) := by
  intro a b he
  apply of_injective (inj hu hv) i
  rw [← pe, ← pe, he]

lemma back (i) (a : Fam G H i) :
    emb u v i a ∈ amalgamSubgroup u v ↔ a ∈ (incl u v i).range := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,ei hu hv i ((common u v i c).trans hc)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,(common u v i c).symm⟩

lemma inter : (amalgamInl u v).range ⊓ (amalgamInr u v).range = amalgamSubgroup u v := by
  refine le_antisymm ?_ (le_inf (sub u v false) (sub u v true))
  rintro x ⟨⟨g,rfl⟩,⟨h,hh⟩⟩
  change emb u v true h = emb u v false g at hh
  have he : proj u v (emb u v false g) ∈ (base (incl u v)).range := by
    rw [← inf_of_range_eq_base_range (inj hu hv) (show false ≠ true by decide)]
    exact ⟨⟨g,(pe _ _ _ _).symm⟩,⟨h,by erw [← hh, pe]⟩⟩
  obtain ⟨c,hc⟩ := he
  erw [pe, ← of_apply_eq_base _ false] at hc
  exact ⟨c,congrArg (emb u v false) (of_injective (inj hu hv) false hc)⟩

lemma conjugate (hm : IsMalnormal u.range) (w : AmalgamProd u v)
    (h : ∃ x ∈ amalgamSubgroup u v, x ≠ 1 ∧ w*x*w⁻¹ ∈ amalgamSubgroup u v) :
    w ∈ (amalgamInr u v).range := by
  obtain ⟨x,hx,hn,hw⟩ := h
  rcases allGood u v w with h | ⟨i,h⟩
  · exact sub u v true h
  have mal : ∀ a ∈ (emb u v false).range, a ∉ amalgamSubgroup u v →
      ∀ y ∈ amalgamSubgroup u v, y ≠ 1 → a*y*a⁻¹ ∉ amalgamSubgroup u v := by
    rintro _ ⟨a,rfl⟩ ha y hy hne he
    obtain ⟨b,rfl⟩ := sub u v false hy
    rw [← map_inv, ← map_mul, ← map_mul] at he
    have e : b = 1 := hm a (mt (back hu hv false a).mpr ha) b
      ((back hu hv false b).mp hy) ((back hu hv false _).mp he)
    exact hne (by rw [e,map_one])
  have res := reduce (sub u v) mal (fun j y => R (incl u v) j (proj u v y))
    (by
      rintro j _ ⟨a,rfl⟩ ha
      rw [pe]
      refine ⟨[⟨j,a⟩], ?_, by cases j <;> simp, by simp⟩
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact mt (back hu hv j a).mpr ha)
    (by
      rintro j _ ⟨a,rfl⟩ ha y hy
      rw [map_mul,map_mul,map_inv,pe]
      exact wrap a (mt (back hu hv j a).mpr ha) hy)
    hx hn h
  rcases res with hr | hr
  · exfalso
    apply outside (inj hu hv) hr
    obtain ⟨c,hc⟩ := hw
    refine ⟨c,?_⟩
    rw [← hc, ← of_apply_eq_base _ false, ← pe]
    rfl
  · exact hr.2.1

lemma height (m : ℕ) (hm : IsMalnormal u.range) (hh : HasHeightLe v.range m) :
    HasHeightLe (amalgamSubgroup u v) m := by
  intro g hg
  let f := amalgamInr u v
  let B := amalgamSubgroup u v
  have iffB : ∀ a, f a ∈ B ↔ a ∈ v.range := fun a => back hu hv true a
  by_cases h : ∃ x, (∀ i, (g i)⁻¹*x*g i ∈ B) ∧ x ≠ 1
  · obtain ⟨x,hx,hn⟩ := h
    have mem : ∀ i, ∃ a, f a = (g 0)⁻¹*g i := by
      intro i
      apply conjugate hu hv hm
      refine ⟨_,hx i,fun e => hn ?_,?_⟩
      · calc
          x = g i*((g i)⁻¹*x*g i)*(g i)⁻¹ := by group
          _ = 1 := by rw [e]; group
      · convert hx 0 using 1
        group
    choose a ha using mem
    have sep : ∀ i j, i ≠ j → (a i)⁻¹*a j ∉ v.range := by
      intro i j hij he
      apply hg i j hij
      have ht := (iffB _).mpr he
      rw [map_mul,map_inv,ha,ha] at ht
      convert ht using 1
      group
    apply ((hh a sep).image (fun b => g 0 * f b * (g 0)⁻¹)).subset
    intro y hy
    obtain ⟨b,hb⟩ : ∃ b, f b = (g 0)⁻¹*y*g 0 := sub u v true (hy 0)
    refine ⟨b,?_,by dsimp only; rw [hb]; group⟩
    intro i
    apply (iffB _).mp
    rw [map_mul,map_mul,map_inv,ha,hb]
    convert hy i using 1
    group
  · exact (Set.finite_singleton 1).subset fun x hx => by
      show x = 1
      exact Classical.byContradiction fun hn => h ⟨x,hx,hn⟩

end OMA.Aux_mo_496565
open OMA.Aux_mo_496565

theorem OMA.solution : type_of% @OMA.S_mo_496565.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro G H C _ _ _ u v hu hv
    exact ⟨ei hu hv false, ei hu hv true, agree u v, inter hu hv⟩
  · intro G H C _ _ _ u v hu hv
    exact conjugate hu hv
  · intro G H C _ _ _ u v m hu hv
    exact height hu hv m
  intro Γ _ K
  refine ⟨?_,?_,?_⟩
  · intro hk g _
    apply (hk.image (fun x => g 0*x*(g 0)⁻¹)).subset
    intro x hx
    exact ⟨_,hx 0,by group⟩
  · intro hm g hg
    apply (Set.finite_singleton 1).subset
    intro x hx
    have he := hm _ (hg 0 1 (by decide)) _ (hx 1) (by
      convert hx 0 using 1
      group)
    show x = 1
    calc
      x = g 1*((g 1)⁻¹*x*g 1)*(g 1)⁻¹ := by group
      _ = 1 := by rw [he]; group
  · intro hh g hg
    let a : Fin 2 → Γ := ![1,g]
    have sep : ∀ i j, i ≠ j → (a i)⁻¹*a j ∉ K := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [a,hg]
    apply (hh a sep).subset
    intro x hx i
    fin_cases i
    · simpa [a] using hx.1
    · exact hx.2
