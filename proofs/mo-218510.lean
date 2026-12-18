import OMAStatements.S_mo_218510

namespace OMA_Helpers

open Set

local instance natTopology : TopologicalSpace ℕ := ⊥
local instance bitTopology : TopologicalSpace (Fin 2) := ⊥
local instance natDiscrete : DiscreteTopology ℕ := ⟨rfl⟩
local instance bitDiscrete : DiscreteTopology (Fin 2) := ⟨rfl⟩

abbrev Baire := ℕ → ℕ
abbrev Bits := ℕ → Fin 2

def support (x : Bits) : Set ℕ := {i | x i = 1}

noncomputable def bits (A : Set ℕ) : Bits := by
  classical
  exact fun i => if i ∈ A then 1 else 0

@[simp] theorem support_bits (A : Set ℕ) : support (bits A) = A := by
  classical
  ext i
  simp [support, bits]

def tail (n : ℕ) (A : Set ℕ) : Set ℕ := A ∩ Ici n

def agree {D : Type} (n : ℕ) (x y : ℕ → D) : Prop :=
  ∀ i < n, x i = y i

theorem agree.mono {D : Type} {n m : ℕ} {x y : ℕ → D}
    (h : agree n x y) (hm : m ≤ n) : agree m x y :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

theorem agree.symm {D : Type} {n : ℕ} {x y : ℕ → D}
    (h : agree n x y) : agree n y x := fun i hi => (h i hi).symm

theorem agree.trans {D : Type} {n : ℕ} {x y z : ℕ → D}
    (h : agree n x y) (h' : agree n y z) : agree n x z := fun i hi => (h i hi).trans (h' i hi)

theorem open_agree {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (n : ℕ) (x : ℕ → D) : IsOpen {y | agree n x y} := by
  have he : {y | agree n x y} = ⋂ i : Fin n, (fun y : ℕ → D => y i) ⁻¹' {x i} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, agree]
    exact ⟨fun h i => (h i i.isLt).symm, fun h i hi => (h ⟨i, hi⟩).symm⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.val)

theorem prefix_open {D : Type} [TopologicalSpace D] {U : Set (ℕ → D)}
    (hU : IsOpen U) {x : ℕ → D} (hx : x ∈ U) :
    ∃ n, ∀ y, agree n x y → y ∈ U := by
  obtain ⟨s, V, hV, hs⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨s.sup id + 1, fun y hy => hs ?_⟩
  intro i hi
  rw [← hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact (hV i hi).2

theorem finite_bound {A : Set ℕ} (h : A.Finite) : ∃ n, ∀ i ∈ A, i < n := by
  classical
  refine ⟨h.toFinset.sup id + 1, fun i hi => ?_⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (h.mem_toFinset.mpr hi))

theorem support_cont {f : Baire → Bits} (hf : Continuous f) {F : Set ℕ}
    (hF : F.Finite) : IsOpen {x | F ⊆ support (f x)} := by
  have := hF.to_subtype
  have he : {x | F ⊆ support (f x)} =
      ⋂ i : F, (fun x : Baire => f x i) ⁻¹' {1} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i => h i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete _).preimage ((continuous_apply i.val).comp hf)

theorem ideal_down (I : Order.Ideal (Set ℕ)) {A B : Set ℕ}
    (h : A ⊆ B) (hB : B ∈ I) : A ∈ I := I.lower h hB

theorem ideal_union (I : Order.Ideal (Set ℕ)) {A B : Set ℕ}
    (hA : A ∈ I) (hB : B ∈ I) : A ∪ B ∈ I := I.sup_mem hA hB

theorem ideal_tail (I : Order.Ideal (Set ℕ))
    (hf : ∀ A : Set ℕ, A.Finite → A ∈ I) {A : Set ℕ} {n : ℕ}
    (h : tail n A ∈ I) : A ∈ I := by
  apply ideal_down I (B := tail n A ∪ Iio n) _ (ideal_union I h (hf _ (finite_lt_nat n)))
  intro i hi
  by_cases hn : n ≤ i
  · exact Or.inl ⟨hi, hn⟩
  · exact Or.inr (Nat.lt_of_not_ge hn)

abbrev Family := Set (Set ℕ)

def Thin (Q : Set ℕ → Prop) (Y : Family) : Prop :=
  ∃ B, Q B ∧ ∃ F : ℕ → Set ℕ,
    (∀ n, (F n).Finite ∧ F n ⊆ tail n B) ∧
    ∀ A ∈ Y, ∃ N, ∀ n ≥ N, ¬ F n ⊆ A

theorem Thin.mono {Q : Set ℕ → Prop} {Y Z : Family} (h : Thin Q Z) (hYZ : Y ⊆ Z) :
    Thin Q Y := by
  obtain ⟨B, hB, F, hF, h⟩ := h
  exact ⟨B, hB, F, hF, fun A hA => h A (hYZ hA)⟩

theorem thin_empty {Q : Set ℕ → Prop} (hQ : ∃ B, Q B) : Thin Q ∅ := by
  obtain ⟨B, hB⟩ := hQ
  exact ⟨B, hB, fun _ => ∅, fun _ => ⟨finite_empty, empty_subset _⟩, by simp⟩

theorem thin_iUnion {Q : Set ℕ → Prop}
    (hQ : ∀ B : ℕ → Set ℕ, (∀ n, Q (B n)) → ∃ C, Q C ∧ ∀ n, (B n \ C).Finite)
    {Y : ℕ → Family} (hY : ∀ n, Thin Q (Y n)) : Thin Q (⋃ n, Y n) := by
  classical
  choose B hB F hF hav using hY
  obtain ⟨C, hC, hdiff⟩ := hQ B hB
  choose L hL using fun n => finite_bound (hdiff n)
  let G (n : ℕ) : Set ℕ := ⋃ i ∈ Iic n, F i (max n (L i))
  refine ⟨C, hC, G, fun n => ⟨(finite_le_nat n).biUnion fun i _ => (hF i _).1, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, _, hj⟩ := mem_iUnion₂.mp hj
    have hh := (hF i _).2 hj
    have hnj : max n (L i) ≤ j := hh.2
    refine ⟨?_, show n ≤ j from le_trans (le_max_left _ _) hnj⟩
    by_contra hn
    exact (not_lt_of_ge (le_trans (le_max_right _ _) hnj)) (hL i j ⟨hh.1, hn⟩)
  · intro A hA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hA
    obtain ⟨N, hN⟩ := hav i A hi
    refine ⟨max N i, fun n hn hs => ?_⟩
    have hni : i ≤ n := le_trans (le_max_right _ _) hn
    exact hN _ (le_trans (le_trans (le_max_left _ _) hn) (le_max_left _ _))
      (fun j hj => hs (mem_iUnion₂.mpr ⟨i, hni, hj⟩))

theorem thin_iUnion_countable {Q : Set ℕ → Prop}
    (hQ : ∀ B : ℕ → Set ℕ, (∀ n, Q (B n)) → ∃ C, Q C ∧ ∀ n, (B n \ C).Finite)
    {J : Type} [Countable J] [Nonempty J] {Y : J → Family} (hY : ∀ j, Thin Q (Y j)) :
    Thin Q (⋃ j, Y j) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat J
  apply (thin_iUnion hQ (fun n => hY (a n))).mono
  intro A hA
  obtain ⟨j, hj⟩ := mem_iUnion.mp hA
  obtain ⟨n, rfl⟩ := ha j
  exact mem_iUnion.mpr ⟨n, hj⟩

def Hull (Y : Family) : Family :=
  {A | ∀ F : Set ℕ, F.Finite → F ⊆ A → ∃ B ∈ Y, F ⊆ B}

def Hereditary (K : Family) : Prop := ∀ ⦃A B : Set ℕ⦄, A ⊆ B → B ∈ K → A ∈ K

def Detects (K : Family) : Prop :=
  ∀ ⦃A : Set ℕ⦄, (∀ F : Set ℕ, F.Finite → F ⊆ A → F ∈ K) → A ∈ K

theorem hull_hereditary (Y : Family) : Hereditary (Hull Y) :=
  by
    intro A B h hB F hF hFA
    exact hB F hF (hFA.trans h)

theorem hull_detects (Y : Family) : Detects (Hull Y) :=
  by
    intro A h F hF hFA
    exact h F hF hFA F hF Subset.rfl

theorem not_thin_tail {Q : Set ℕ → Prop} {Y : Family} (h : ¬ Thin Q Y)
    {B : Set ℕ} (hB : Q B) : ∃ n, tail n B ∈ Hull Y := by
  classical
  by_contra hn
  push Not at hn
  have hex : ∀ n, ∃ F : Set ℕ, F.Finite ∧ F ⊆ tail n B ∧ ∀ A ∈ Y, ¬ F ⊆ A := by
    intro n
    have h' : tail n B ∉ Hull Y := hn n
    simp only [Hull, mem_ofPred_eq] at h'
    push Not at h'
    exact h'
  choose F hF hsub hbad using hex
  exact h ⟨B, hB, F, fun n => ⟨hF n, hsub n⟩, fun A hA => ⟨0, fun n _ => hbad n A hA⟩⟩

abbrev Code := Σ n : ℕ, Fin n → ℕ

def code (n : ℕ) (x : Baire) : Code := ⟨n, fun i => x i⟩

def box (s : Code) : Set Baire := {x | ∀ i : Fin s.1, x i = s.2 i}

theorem mem_box {n : ℕ} {x y : Baire} : y ∈ box (code n x) ↔ agree n x y :=
  ⟨fun h i hi => (h ⟨i, hi⟩).symm, fun h i => (h i i.isLt).symm⟩

def prune (Q : Set ℕ → Prop) (g : Baire → Set ℕ) : Set Baire :=
  {x | ∀ n, ¬ Thin Q (g '' box (code n x))}

theorem isClosed_prune (Q : Set ℕ → Prop) (g : Baire → Set ℕ) : IsClosed (prune Q g) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : ∃ n, Thin Q (g '' box (code n x)) := by
    simpa [prune] using hx
  obtain ⟨n, hn⟩ := hx'
  refine Filter.mem_of_superset ((open_agree n x).mem_nhds (fun _ _ => rfl)) ?_
  intro y hy hyn
  have he : code n x = code n y := congrArg (Sigma.mk n) (funext fun i => hy i i.isLt)
  exact hyn n (he ▸ hn)

theorem thin_removed {Q : Set ℕ → Prop}
    (hne : ∃ B, Q B)
    (hQ : ∀ B : ℕ → Set ℕ, (∀ n, Q (B n)) → ∃ C, Q C ∧ ∀ n, (B n \ C).Finite)
    (g : Baire → Set ℕ) : Thin Q (g '' (prune Q g)ᶜ) := by
  classical
  let Y (s : Code) : Family := if Thin Q (g '' box s) then g '' box s else ∅
  have hY (s : Code) : Thin Q (Y s) := by
    dsimp [Y]
    split_ifs with h
    · exact h
    · exact thin_empty hne
  apply (thin_iUnion_countable hQ hY).mono
  rintro A ⟨x, hx, rfl⟩
  have hx' : ∃ n, Thin Q (g '' box (code n x)) := by simpa [prune] using hx
  obtain ⟨n, hn⟩ := hx'
  refine mem_iUnion.mpr ⟨code n x, ?_⟩
  simpa only [Y, if_pos hn] using (mem_image_of_mem g (mem_box.mpr (fun _ _ => rfl)))

theorem thin_union {Q : Set ℕ → Prop}
    (hQ : ∀ B : ℕ → Set ℕ, (∀ n, Q (B n)) → ∃ C, Q C ∧ ∀ n, (B n \ C).Finite)
    {Y Z : Family} (hy : Thin Q Y) (hz : Thin Q Z) : Thin Q (Y ∪ Z) := by
  classical
  let W (n : ℕ) := if n = 0 then Y else Z
  have hw (n : ℕ) : Thin Q (W n) := by
    dsimp [W]
    split_ifs <;> assumption
  apply (thin_iUnion hQ hw).mono
  intro A hA
  rcases hA with h | h
  · exact mem_iUnion.mpr ⟨0, by simpa [W] using h⟩
  · exact mem_iUnion.mpr ⟨1, by simpa [W] using h⟩

theorem prune_large {Q : Set ℕ → Prop} {g : Baire → Set ℕ}
    (hne : ∃ B, Q B)
    (hQ : ∀ B : ℕ → Set ℕ, (∀ n, Q (B n)) → ∃ C, Q C ∧ ∀ n, (B n \ C).Finite)
    {s : Code} (h : ¬ Thin Q (g '' box s)) : ¬ Thin Q (g '' (prune Q g ∩ box s)) := by
  intro hn
  apply h
  apply (thin_union hQ hn (thin_removed hne hQ g)).mono
  classical
  rintro A ⟨x, hx, rfl⟩
  by_cases hp : x ∈ prune Q g
  · exact Or.inl (mem_image_of_mem g ⟨hp, hx⟩)
  · exact Or.inr (mem_image_of_mem g hp)

theorem fuse_prefix (u : ℕ → Baire) (l : ℕ → ℕ)
    (hl : ∀ n, l n < l (n+1)) (hu : ∀ n, agree (l n) (u n) (u (n+1))) :
    ∃ x, ∀ n, agree (l n) (u n) x := by
  have hn : ∀ n, n ≤ l n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := hl n; omega
  have hstep : ∀ n m, n ≤ m → agree (l n) (u n) (u m) := by
    intro n m h
    induction h with
    | refl => exact fun _ _ => rfl
    | @step m hnm ih =>
      have hmono : Monotone l := monotone_nat_of_le_succ (fun i => (hl i).le)
      exact ih.trans ((hu m).mono (hmono hnm))
  refine ⟨fun i => u (i+1) i, fun n i hi => ?_⟩
  rcases le_total n (i+1) with h | h
  · exact hstep _ _ h i hi
  · exact (hstep _ _ h i (by have := hn (i+1); omega)).symm

theorem thin_on_positive (I : Order.Ideal (Set ℕ)) {f : Baire → Bits}
    (hf : Continuous f) (hr : ∀ x, support (f x) ∈ I)
    (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I) {X : Set ℕ} (hX : X ∉ I) :
    Thin (fun B => B = X) (range (support ∘ f)) := by
  classical
  by_contra hnt
  let Q : Set ℕ → Prop := fun B => B = X
  let g : Baire → Set ℕ := support ∘ f
  let P := prune Q g
  have hne : ∃ B, Q B := ⟨X, rfl⟩
  have hdir (B : ℕ → Set ℕ) (hB : ∀ n, Q (B n)) :
      ∃ C, Q C ∧ ∀ n, (B n \ C).Finite := by
    refine ⟨X, rfl, fun n => ?_⟩
    rw [show B n = X from hB n, sdiff_self]
    exact finite_empty
  obtain ⟨x₀, hx₀⟩ : P.Nonempty := by
    by_contra hP
    apply hnt
    apply (thin_removed hne hdir g).mono
    rintro A ⟨x, rfl⟩
    exact mem_image_of_mem g (fun h => hP ⟨x, h⟩)
  have hext (x : Baire) (hx : x ∈ P) (n : ℕ) :
      ∃ k, tail k X ∈ Hull (g '' (P ∩ box (code n x))) :=
    not_thin_tail (prune_large hne hdir (hx n)) rfl
  let St := {p : (P × ℕ × ℕ) × (P × ℕ × ℕ) × ℕ //
    tail p.1.2.2 X ∈ Hull (g '' (P ∩ box (code p.1.2.1 p.1.1.val))) ∧
    tail p.2.1.2.2 X ∈ Hull (g '' (P ∩ box (code p.2.1.2.1 p.2.1.1.val))) ∧
    p.1.2.2 ≤ p.2.2}
  let lft (p : St) : P := p.val.1.1
  let rgt (p : St) : P := p.val.2.1.1
  let ll (p : St) : ℕ := p.val.1.2.1
  let rr (p : St) : ℕ := p.val.2.1.2.1
  let lk (p : St) : ℕ := p.val.1.2.2
  let rk (p : St) : ℕ := p.val.2.1.2.2
  let fr (p : St) : ℕ := p.val.2.2
  obtain ⟨k₀, hk₀⟩ := hext x₀ hx₀ 0
  let p₀ : St := ⟨((⟨x₀, hx₀⟩, 0, k₀), (⟨x₀, hx₀⟩, 0, k₀), k₀), hk₀, hk₀, le_rfl⟩
  have extend (x : P) (n k a b : ℕ) (hka : k ≤ a)
      (hk : tail k X ∈ Hull (g '' (P ∩ box (code n x.val)))) :
      ∃ (y : P) (m j : ℕ), n < m ∧ agree n x.val y.val ∧
        tail j X ∈ Hull (g '' (P ∩ box (code m y.val))) ∧
        ∀ z, agree m y.val z → X ∩ Ico a b ⊆ g z := by
    have hF : (X ∩ Ico a b).Finite := (finite_lt_nat b).subset (fun i hi => hi.2.2)
    obtain ⟨_, ⟨y, hy, rfl⟩, hFy⟩ := hk _ hF (fun i hi => ⟨hi.1, le_trans hka hi.2.1⟩)
    obtain ⟨m, hm⟩ := prefix_open (support_cont hf hF) hFy
    let m' := max (n+1) m
    obtain ⟨j, hj⟩ := hext y hy.1 m'
    exact ⟨⟨y, hy.1⟩, m', j, by dsimp [m']; omega, mem_box.mp hy.2, hj,
      fun z hz => hm z (hz.mono (le_max_right _ _))⟩
  let Step (p q : St) : Prop :=
    ll p < ll q ∧ rr p < rr q ∧ fr p < fr q ∧
    agree (ll p) (lft p).val (lft q).val ∧ agree (rr p) (rgt p).val (rgt q).val ∧
    ∀ x y, agree (ll q) (lft q).val x → agree (rr q) (rgt q).val y →
      X ∩ Ico (fr p) (fr q) ⊆ g x ∪ g y
  have hstep : ∀ p, ∃ q, Step p q := by
    intro p
    let a := max (fr p + 1) (rk p)
    obtain ⟨x, m, k, hm, hx, hk, hcover⟩ :=
      extend (lft p) (ll p) (lk p) (fr p) a p.property.2.2 p.property.1
    let b := max (a+1) k
    obtain ⟨y, n, j, hn, hy, hj, hcover'⟩ :=
      extend (rgt p) (rr p) (rk p) a b (le_max_right _ _) p.property.2.1
    let q : St := ⟨((x, m, k), (y, n, j), b), hk, hj, le_max_right _ _⟩
    refine ⟨q, hm, hn, ?_, hx, hy, ?_⟩
    · change fr p < b
      dsimp [b, a]
      omega
    · intro u v hu hv i hi
      change i ∈ X ∩ Ico (fr p) b at hi
      by_cases hia : i < a
      · exact Or.inl (hcover u hu ⟨hi.1, hi.2.1, hia⟩)
      · exact Or.inr (hcover' v hv ⟨hi.1, Nat.le_of_not_gt hia, hi.2.2⟩)
  let p : ℕ → St := Nat.rec p₀ (fun _ q => (hstep q).choose)
  have hp (n : ℕ) : Step (p n) (p (n+1)) := (hstep (p n)).choose_spec
  obtain ⟨x, hx⟩ := fuse_prefix (fun n => (lft (p n)).val) (fun n => ll (p n))
    (fun n => (hp n).1) (fun n => (hp n).2.2.2.1)
  obtain ⟨y, hy⟩ := fuse_prefix (fun n => (rgt (p n)).val) (fun n => rr (p n))
    (fun n => (hp n).2.1) (fun n => (hp n).2.2.2.2.1)
  apply hX
  apply ideal_tail I hfin (n := fr (p 0))
  apply ideal_down I _ (ideal_union I (hr x) (hr y))
  intro i hi
  have hfr : ∀ n, n ≤ fr (p n) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := (hp n).2.2.1; omega
  have hbound : ∃ n, i < fr (p (n+1)) := ⟨i, by have := hfr (i+1); omega⟩
  let n := Nat.find hbound
  have hn : i < fr (p (n+1)) := Nat.find_spec hbound
  have hlo : fr (p n) ≤ i := by
    by_cases h : n = 0
    · simpa [h] using hi.2
    · have hlt : n - 1 < Nat.find hbound := by change n - 1 < n; omega
      have hh := Nat.find_min hbound hlt
      have he : n - 1 + 1 = n := by omega
      rw [he] at hh
      omega
  exact (hp n).2.2.2.2.2 x y (hx (n+1)) (hy (n+1)) ⟨hi.1, hlo, hn⟩

def Good (I : Order.Ideal (Set ℕ)) (K : Family) : Prop :=
  Hereditary K ∧ Detects K ∧ ∀ A ∈ I, ∃ n, tail n A ∈ K

theorem good_univ (I : Order.Ideal (Set ℕ)) : Good I univ :=
  by
    refine ⟨?_, ?_, fun _ _ => ⟨0, mem_univ _⟩⟩
    · intro A B h hB
      exact mem_univ A
    · intro A h
      exact mem_univ A

theorem good_inter {I : Order.Ideal (Set ℕ)} {K L : Family} (hK : Good I K) (hL : Good I L) :
    Good I (K ∩ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B h hB
    exact ⟨hK.1 h hB.1, hL.1 h hB.2⟩
  · intro A h
    exact ⟨hK.2.1 (fun F hF hs => (h F hF hs).1), hL.2.1 (fun F hF hs => (h F hF hs).2)⟩
  · intro A hA
    obtain ⟨n, hn⟩ := hK.2.2 A hA
    obtain ⟨m, hm⟩ := hL.2.2 A hA
    exact ⟨max n m, hK.1 (B := tail n A) (fun i hi => ⟨hi.1, show n ≤ i from le_trans (le_max_left _ _) hi.2⟩) hn,
      hL.1 (B := tail m A) (fun i hi => ⟨hi.1, show m ≤ i from le_trans (le_max_right _ _) hi.2⟩) hm⟩

theorem isClosed_family {M : Type} [TopologicalSpace M] {A : M → Set ℕ} {K : Family}
    (hK : Hereditary K) (hd : Detects K) (hA : ∀ i, IsOpen {x | i ∈ A x}) :
    IsClosed {x | A x ∈ K} := by
  classical
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨F, hF, hs, hnot⟩ : ∃ F : Set ℕ, F.Finite ∧ F ⊆ A x ∧ F ∉ K := by
    by_contra hh
    apply hx
    apply hd
    intro F hF hs
    by_contra hF'
    exact hh ⟨F, hF, hs, hF'⟩
  have := hF.to_subtype
  have ho : IsOpen (⋂ i : F, {y : M | i.val ∈ A y}) :=
    isOpen_iInter_of_finite (fun i => hA i.val)
  refine Filter.mem_of_superset (ho.mem_nhds (mem_iInter.mpr fun i => hs i.property)) ?_
  intro y hy hyK
  exact hnot (hK (fun i hi => mem_iInter.mp hy ⟨i, hi⟩) hyK)

theorem closed_tail_family {K : Family} (hh : Hereditary K) (hd : Detects K) (m : ℕ) :
    IsClosed {x : Bits | tail m (support x) ∈ K} := by
  apply isClosed_family hh hd
  intro i
  by_cases hi : m ≤ i
  · simpa [tail, support, hi, preimage] using (isOpen_discrete {1}).preimage
      (continuous_apply i : Continuous fun x : Bits => x i)
  · simp [tail, hi]

theorem open_of_cover {M : Type} [TopologicalSpace M] [BaireSpace M] [Nonempty M]
    {C : ℕ → Set M} (hC : ∀ n, IsClosed (C n)) (hc : ∀ x, ∃ n, x ∈ C n) :
    ∃ (n : ℕ) (U : Set M), IsOpen U ∧ U.Nonempty ∧ U ⊆ C n := by
  classical
  by_contra h
  have hd (n : ℕ) : Dense (C n)ᶜ := by
    apply dense_iff_inter_open.mpr
    intro U ho hn
    by_contra hnone
    apply h
    refine ⟨n, U, ho, hn, fun x hx => ?_⟩
    by_contra hxc
    exact hnone ⟨x, hx, hxc⟩
  have hD := dense_iInter_of_isOpen (fun n => (hC n).isOpen_compl) hd
  obtain ⟨x, hx⟩ := hD.nonempty
  obtain ⟨n, hn⟩ := hc x
  exact mem_iInter.mp hx n hn

theorem separate_good (I : Order.Ideal (Set ℕ)) {f : Baire → Bits}
    (hf : Continuous f) (hr : ∀ x, support (f x) ∈ I)
    (hs : ∀ A ∈ I, ∃ x, support (f x) = A)
    (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I) {X : Set ℕ} (hX : X ∉ I) :
    ∃ K, Good I K ∧ ∀ n, tail n X ∉ K := by
  obtain ⟨_, rfl, F, hF, havoid⟩ := thin_on_positive I hf hr hfin hX
  have hav A (hA : A ∈ I) : ∃ N, ∀ n ≥ N, ¬ F n ⊆ A := by
    obtain ⟨x, rfl⟩ := hs A hA
    exact havoid _ (mem_range_self x)
  obtain ⟨N, hN⟩ := hav ∅ (hfin ∅ finite_empty)
  let K : Family := {A | ∀ n ≥ N, ¬ F n ⊆ A}
  refine ⟨K, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B hab hb n hn h
    exact hb n hn (h.trans hab)
  · intro A ha n hn h
    exact ha (F n) (hF n).1 h n hn Subset.rfl
  · intro A ha
    obtain ⟨M, hM⟩ := hav A ha
    obtain ⟨t, ht⟩ := finite_bound ((finite_lt_nat M).biUnion fun n _ => (hF n).1)
    refine ⟨t, fun n hn h => ?_⟩
    by_cases hnm : M ≤ n
    · exact hM n hnm (fun i hi => (h hi).1)
    · apply hN n hn
      intro i hi
      have hh := ht i (mem_iUnion₂.mpr ⟨n, Nat.lt_of_not_ge hnm, hi⟩)
      exact (not_lt_of_ge (h hi).2 hh).elim
  · intro n h
    exact h (max n N) (le_max_right _ _)
      (fun i hi => ⟨((hF _).2 hi).1, show n ≤ i from le_trans (le_max_left _ _) ((hF _).2 hi).2⟩)

theorem basis_good (I : Order.Ideal (Set ℕ)) {f : Baire → Bits}
    (hf : Continuous f) (hr : ∀ x, support (f x) ∈ I)
    (hs : ∀ A ∈ I, ∃ x, support (f x) = A)
    (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hp : ∀ B : ℕ → Set ℕ, (∀ n, B n ∈ I) → ∃ C ∈ I, ∀ n, (B n \ C).Finite) :
    ∃ E : ℕ → Family, (∀ n, Good I (E n)) ∧
      ∀ K, Good I K → ∃ n m, ∀ A ∈ E n, ∀ B ∈ E m, A ∪ B ∈ K := by
  classical
  let Q : Set ℕ → Prop := (· ∈ I)
  let g : Baire → Set ℕ := support ∘ f
  let P := prune Q g
  have hne : ∃ B, Q B := ⟨∅, hfin _ finite_empty⟩
  have hnot : ¬ Thin Q (range g) := by
    rintro ⟨B, hB, F, hF, hav⟩
    obtain ⟨x, hx⟩ := hs B hB
    obtain ⟨N, hN⟩ := hav B ⟨x, hx⟩
    exact hN N le_rfl (fun i hi => ((hF N).2 hi).1)
  have hP : P.Nonempty := by
    by_contra h
    apply hnot
    apply (thin_removed hne hp g).mono
    rintro A ⟨x, rfl⟩
    exact mem_image_of_mem g (fun h' => h ⟨x, h'⟩)
  let : Nonempty P := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  let : PolishSpace P := (isClosed_prune Q g).polishSpace
  let T (s : Code) := g '' (P ∩ box s)
  let L (s : Code) (n : ℕ) := Hull (tail n '' T s)
  let D (a : Code × ℕ) := if ¬ Thin Q (T a.1) then L a.1 a.2 else univ
  have hD (a : Code × ℕ) : Good I (D a) := by
    by_cases h : ¬ Thin Q (T a.1)
    · simp only [D, if_pos h]
      refine ⟨hull_hereditary _, hull_detects _, fun A hA => ?_⟩
      obtain ⟨k, hk⟩ := not_thin_tail h hA
      refine ⟨max k a.2, fun F hF hsF => ?_⟩
      obtain ⟨B, hB, hFB⟩ := hk F hF (fun i hi => ⟨(hsF hi).1,
        show k ≤ i from le_trans (le_max_left _ _) (hsF hi).2⟩)
      exact ⟨tail a.2 B, mem_image_of_mem _ hB, fun i hi =>
        ⟨hFB hi, show a.2 ≤ i from le_trans (le_max_right _ _) (hsF hi).2⟩⟩
    · simp only [D, if_neg h]
      exact good_univ I
  obtain ⟨e, he⟩ := exists_surjective_nat (Code × ℕ)
  refine ⟨D ∘ e, fun n => hD (e n), fun K hK => ?_⟩
  let C (n : ℕ) : Set (P × P) := {w | tail n (g w.1.val ∪ g w.2.val) ∈ K}
  have hC (n : ℕ) : IsClosed (C n) := by
    apply isClosed_family hK.1 hK.2.1
    intro i
    by_cases hi : n ≤ i
    · have h1 : Continuous (fun w : P × P => f w.1.val i) :=
        (continuous_apply i).comp (hf.comp (continuous_subtype_val.comp continuous_fst))
      have h2 : Continuous (fun w : P × P => f w.2.val i) :=
        (continuous_apply i).comp (hf.comp (continuous_subtype_val.comp continuous_snd))
      simpa [tail, g, support, hi, preimage, union_def] using
        ((isOpen_discrete {1}).preimage h1).union ((isOpen_discrete {1}).preimage h2)
    · simp [tail, hi]
  have hcov (w : P × P) : ∃ n, w ∈ C n :=
    hK.2.2 _ (ideal_union I (hr w.1.val) (hr w.2.val))
  obtain ⟨n, U, hU, ⟨⟨x, y⟩, hxy⟩, hu⟩ := open_of_cover hC hcov
  obtain ⟨V, W, hV, hW, hx, hy, hvw⟩ := isOpen_prod_iff.mp hU x y hxy
  obtain ⟨V', hV', heV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨W', hW', heW⟩ := isOpen_induced_iff.mp hW
  obtain ⟨p, hpV⟩ := prefix_open hV' (show x.val ∈ V' from by rw [← mem_preimage, heV]; exact hx)
  obtain ⟨q, hqW⟩ := prefix_open hW' (show y.val ∈ W' from by rw [← mem_preimage, heW]; exact hy)
  have hxT : ¬ Thin Q (T (code p x.val)) := prune_large hne hp (x.property p)
  have hyT : ¬ Thin Q (T (code q y.val)) := prune_large hne hp (y.property q)
  obtain ⟨i, hei⟩ := he (code p x.val, n)
  obtain ⟨j, hej⟩ := he (code q y.val, n)
  refine ⟨i, j, fun A hA B hB => ?_⟩
  change A ∈ D (e i) at hA
  change B ∈ D (e j) at hB
  have hA' : A ∈ L (code p x.val) n := by simpa [hei, D, hxT] using hA
  have hB' : B ∈ L (code q y.val) n := by simpa [hej, D, hyT] using hB
  apply hK.2.1
  intro F hF hFsub
  obtain ⟨_, ⟨_, ⟨u, hu', rfl⟩, rfl⟩, hFA⟩ := hA' (F ∩ A) (hF.subset inter_subset_left) inter_subset_right
  obtain ⟨_, ⟨_, ⟨v, hv', rfl⟩, rfl⟩, hFB⟩ := hB' (F ∩ B) (hF.subset inter_subset_left) inter_subset_right
  have huc : (⟨⟨u, hu'.1⟩, ⟨v, hv'.1⟩⟩ : P × P) ∈ C n := by
    apply hu (hvw ⟨?_, ?_⟩)
    · rw [← heV]
      exact hpV u (mem_box.mp hu'.2)
    · rw [← heW]
      exact hqW v (mem_box.mp hv'.2)
  apply hK.1 _ huc
  intro z hz
  rcases hFsub hz with h | h
  · exact ⟨Or.inl (hFA ⟨hz, h⟩).1, (hFA ⟨hz, h⟩).2⟩
  · exact ⟨Or.inr (hFB ⟨hz, h⟩).1, (hFB ⟨hz, h⟩).2⟩

theorem good_empty {I : Order.Ideal (Set ℕ)} {K : Family} (hK : Good I K)
    (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I) : ∅ ∈ K := by
  obtain ⟨n, hn⟩ := hK.2.2 ∅ (hfin _ finite_empty)
  exact hK.1 (empty_subset _) hn

theorem good_sequence (I : Order.Ideal (Set ℕ)) {f : Baire → Bits}
    (hf : Continuous f) (hr : ∀ x, support (f x) ∈ I)
    (hs : ∀ A ∈ I, ∃ x, support (f x) = A)
    (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hp : ∀ B : ℕ → Set ℕ, (∀ n, B n ∈ I) → ∃ C ∈ I, ∀ n, (B n \ C).Finite) :
    ∃ K : ℕ → Family, (∀ n, Good I (K n)) ∧
      (∀ n, ∀ A ∈ K (n+1), ∀ B ∈ K (n+1), A ∪ B ∈ K n) ∧
      ∀ A : Set ℕ, A ∈ I ↔ ∀ n, ∃ m, tail m A ∈ K n := by
  classical
  obtain ⟨E, hE, hbase⟩ := basis_good I hf hr hs hfin hp
  have hbase' := hbase
  choose i j hpair using hbase'
  let next (n : ℕ) (D : {K // Good I K}) : {K // Good I K} :=
    ⟨D.val ∩ (E n ∩ (E (i D.val D.property) ∩ E (j D.val D.property))),
      good_inter D.property (good_inter (hE n) (good_inter (hE _) (hE _)))⟩
  let seq : ℕ → {K // Good I K} := Nat.rec ⟨univ, good_univ I⟩ next
  let K (n : ℕ) := (seq n).val
  have good (n : ℕ) : Good I (K n) := (seq n).property
  have add (n : ℕ) : ∀ A ∈ K (n+1), ∀ B ∈ K (n+1), A ∪ B ∈ K n :=
    fun A ha B hb => hpair _ (good n) A ha.2.2.1 B hb.2.2.2
  have incl (n : ℕ) : K (n+1) ⊆ E n := fun _ h => h.2.1
  refine ⟨K, good, add, fun A => ⟨fun h n => (good n).2.2 A h, ?_⟩⟩
  intro h
  by_contra hn
  obtain ⟨D, hD, hsep⟩ := separate_good I hf hr hs hfin hn
  obtain ⟨m, j, hj⟩ := hbase D hD
  obtain ⟨t, ht⟩ := h (m+1)
  have he := hj _ (incl m ht) ∅ (good_empty (hE j) hfin)
  exact hsep t (by simpa using he)

theorem compl_union_closed {M : Type} [TopologicalSpace M] {C : ℕ → Set M}
    (hC : ∀ m, IsClosed (C m)) : IsGδ (⋃ m, C m)ᶜ := by
  rw [compl_iUnion]
  exact IsGδ.iInter fun m => (hC m).isOpen_compl.isGδ

theorem pi_of_seq {I : Order.Ideal (Set ℕ)} {K : ℕ → Family}
    (hK : ∀ n, Good I (K n)) (hrep : ∀ A : Set ℕ, A ∈ I ↔ ∀ n, ∃ m, tail m A ∈ K n) :
    OMA.S_mo_218510.IsPi03 {x : Bits | support x ∈ I} := by
  refine ⟨fun n => ⋃ m, {x : Bits | tail m (support x) ∈ K n}, fun n => ?_, ?_⟩
  · exact compl_union_closed (closed_tail_family (hK n).1 (hK n).2.1)
  · ext x
    simpa only [mem_ofPred_eq, mem_iInter, mem_iUnion] using hrep (support x)

theorem positive_rows {I : Order.Ideal (Set ℕ)} {K : ℕ → Family}
    (hK : ∀ n, Good I (K n)) (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hn : ¬ IsGδ {x : Bits | support x ∈ I}ᶜ) :
    ∀ n, ∃ A ∈ K n, A ∉ I := by
  intro n
  by_contra ht
  have hsub : K n ⊆ (I : Set (Set ℕ)) := fun A hA => by
    by_contra hc
    exact ht ⟨A, hA, hc⟩
  apply hn
  have he : {x : Bits | support x ∈ I} = ⋃ m, {x : Bits | tail m (support x) ∈ K n} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ((hK n).2.2 _ hx)
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact ideal_tail I hf (hsub hm)
  rw [he]
  exact compl_union_closed (closed_tail_family (hK n).1 (hK n).2.1)

def blocks (X : ℕ → Set ℕ) (a : ℕ) : ℕ → Set ℕ
  | 0 => ∅
  | l+1 => X (a+1) ∪ blocks X (a+1) l

theorem in_blocks (X : ℕ → Set ℕ) (a l j : ℕ) (hj : j < l) :
    X (a+1+j) ⊆ blocks X a l := by
  induction l generalizing a j with
  | zero => omega
  | succ l ih =>
    cases j with
    | zero => exact fun i hi => Or.inl hi
    | succ j =>
      have he : a + 1 + (j+1) = a + 1 + 1 + j := by omega
      rw [he]
      exact fun i hi => Or.inr (ih (a+1) j (by omega) hi)

theorem union_high {I : Order.Ideal (Set ℕ)} {K : ℕ → Family}
    (hK : ∀ n, Good I (K n)) (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hadd : ∀ n, ∀ A ∈ K (n+1), ∀ B ∈ K (n+1), A ∪ B ∈ K n)
    {X : ℕ → Set ℕ} (hX : ∀ n, X n ∈ K n) (a : ℕ) :
    (⋃ j : ℕ, X (a+1+j)) ∈ K a := by
  classical
  have hbl (l n : ℕ) : blocks X n l ∈ K n := by
    induction l generalizing n with
    | zero => exact good_empty (hK n) hf
    | succ l ih => exact hadd n _ (hX (n+1)) _ (ih (n+1))
  apply (hK a).2.1
  intro F hF hs
  have hfind (i : ℕ) : ∃ j, i ∈ F → i ∈ X (a+1+j) := by
    by_cases hi : i ∈ F
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hi)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose j hj using hfind
  obtain ⟨l, hl⟩ := finite_bound (hF.image j)
  exact (hK a).1 (fun i hi => in_blocks X a l (j i) (hl _ (mem_image_of_mem j hi)) (hj i hi)) (hbl l a)

def miss (C : ℕ → Set Baire) (k t : ℕ) (x : Baire) : Prop :=
  ∀ j ≤ k, ∀ y, agree t x y → y ∉ C j

def event (C : ℕ → Set Baire) (k t : ℕ) (x : Baire) : Prop :=
  miss C k t x ∧ ∀ s < t, ¬ miss C k s x

theorem event_congr {C : ℕ → Set Baire} {k t : ℕ} {x y : Baire}
    (h : agree t x y) : event C k t x ↔ event C k t y := by
  have he (s : ℕ) (hs : s ≤ t) : miss C k s x ↔ miss C k s y :=
    ⟨fun hm j hj z hz => hm j hj z ((h.mono hs).trans hz),
      fun hm j hj z hz => hm j hj z ((h.mono hs).symm.trans hz)⟩
  exact and_congr (he t le_rfl) (forall_congr' fun s =>
    forall_congr' fun hs : s < t => not_congr (he s hs.le))

theorem event_unique {C : ℕ → Set Baire} {k t s : ℕ} {x : Baire}
    (ht : event C k t x) (hs : event C k s x) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (ht.2 s h hs.1).elim
  · exact h
  · exact (hs.2 t h ht.1).elim

theorem exists_event {C : ℕ → Set Baire} (hC : ∀ j, IsClosed (C j))
    {x : Baire} (hx : ∀ j, x ∉ C j) (k : ℕ) : ∃ t, event C k t x := by
  classical
  have h : ∃ t, miss C k t x := by
    induction k with
    | zero =>
      obtain ⟨t, ht⟩ := prefix_open (hC 0).isOpen_compl (hx 0)
      refine ⟨t, fun j hj y hy => ?_⟩
      have he : j = 0 := by omega
      rw [he]
      exact ht y hy
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs⟩ := prefix_open (hC (k+1)).isOpen_compl (hx (k+1))
      refine ⟨max s t, fun j hj y hy => ?_⟩
      by_cases he : j = k+1
      · rw [he]
        exact hs y (hy.mono (le_max_left _ _))
      · exact ht j (by omega) y (hy.mono (le_max_right _ _))
  exact ⟨Nat.find h, Nat.find_spec h, fun s hs => Nat.find_min h hs⟩

def rowPart (C : ℕ → ℕ → Set Baire) (F : ℕ → ℕ → Set ℕ) (x : Baire)
    (n k : ℕ) : Set ℕ := {i | ∃ t, event (C n) k t x ∧ i ∈ F n (n+k+t)}

def row (C : ℕ → ℕ → Set Baire) (F : ℕ → ℕ → Set ℕ) (x : Baire) (n : ℕ) : Set ℕ :=
  ⋃ k, rowPart C F x n k

def output (C : ℕ → ℕ → Set Baire) (F : ℕ → ℕ → Set ℕ) (x : Baire) : Set ℕ :=
  ⋃ n, row C F x n

theorem row_finite {C : ℕ → ℕ → Set Baire} {F : ℕ → ℕ → Set ℕ}
    (hF : ∀ n b, (F n b).Finite) {x : Baire} {n j : ℕ} (hj : x ∈ C n j) :
    (row C F x n).Finite := by
  classical
  apply (finite_lt_nat j).iUnion
  · intro k _
    by_cases h : ∃ t, event (C n) k t x
    · obtain ⟨t, ht⟩ := h
      apply (hF n (n+k+t)).subset
      rintro i ⟨s, hs, hi⟩
      rwa [event_unique ht hs] at hi
    · have he : rowPart C F x n k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i ⟨t, ht, _⟩ => h ⟨t, ht⟩
      rw [he]
      exact finite_empty
  · intro k hk
    apply eq_empty_iff_forall_notMem.mpr
    rintro i ⟨t, ht, _⟩
    exact ht.1 j (Nat.le_of_not_gt hk) x (fun _ _ => rfl) hj

theorem output_continuous {C : ℕ → ℕ → Set Baire} {F : ℕ → ℕ → Set ℕ}
    (hF : ∀ n b, F n b ⊆ Ici b) : Continuous (fun x => bits (output C F x)) := by
  classical
  apply continuous_pi
  intro i
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hm {x y : Baire} (h : agree (i+1) x y) : i ∈ output C F x → i ∈ output C F y := by
    intro hi
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    obtain ⟨t, ht, hFi⟩ := hk
    have hh : n+k+t ≤ i := hF n (n+k+t) hFi
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, t, (event_congr (h.mono (by omega))).mp ht, hFi⟩⟩
  refine Filter.mem_of_superset ((open_agree (i+1) x).mem_nhds (fun _ _ => rfl)) ?_
  intro y hy
  have he := propext ⟨hm hy, hm (agree.symm hy)⟩
  show bits (output C F y) i ∈ V
  change bits (output C F x) i ∈ V at hx
  simpa only [bits, he] using hx

theorem reduce_closed_rows {I : Order.Ideal (Set ℕ)} {K : ℕ → Family}
    (hg : ∀ n, Good I (K n))
    (hadd : ∀ n, ∀ A ∈ K (n+1), ∀ B ∈ K (n+1), A ∪ B ∈ K n)
    (hrep : ∀ A : Set ℕ, A ∈ I ↔ ∀ n, ∃ m, tail m A ∈ K n)
    (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hn : ¬ IsGδ {x : Bits | support x ∈ I}ᶜ)
    (C : ℕ → ℕ → Set Baire) (hC : ∀ n j, IsClosed (C n j)) :
    ∃ f : Baire → Bits, Continuous f ∧
      ∀ x, support (f x) ∈ I ↔ ∀ n, ∃ j, x ∈ C n j := by
  classical
  choose X hX hnX using positive_rows hg hf hn
  have hchoose (n : ℕ) : ∃ k, ∀ b, ∃ F : Set ℕ, F.Finite ∧ F ⊆ tail b (X n) ∧ F ∉ K k := by
    have h : ¬ ∀ k, ∃ b, tail b (X n) ∈ K k := fun he => hnX n ((hrep _).mpr he)
    push Not at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, fun b => ?_⟩
    by_contra hb
    apply hk b
    apply (hg k).2.1
    intro F hF hs
    by_contra hnF
    exact hb ⟨F, hF, hs, hnF⟩
  choose bad F hF hs hbad using hchoose
  refine ⟨fun x => bits (output C F x), output_continuous (fun n b i hi => (hs n b hi).2), ?_⟩
  intro x
  rw [support_bits]
  constructor
  · intro hi n
    by_contra hex
    have hx : ∀ j, x ∉ C n j := fun j hj => hex ⟨j, hj⟩
    obtain ⟨m, hm⟩ := (hrep _).mp hi (bad n)
    obtain ⟨t, ht⟩ := exists_event (hC n) hx m
    apply hbad n (n+m+t)
    apply (hg (bad n)).1 _ hm
    intro i hi
    refine ⟨mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, t, ht, hi⟩⟩, ?_⟩
    have hh : n+m+t ≤ i := (hs n _ hi).2
    show m ≤ i
    omega
  · intro hx
    apply (hrep _).mpr
    intro a
    have fr (n : ℕ) : (row C F x n).Finite := by
      obtain ⟨j, hj⟩ := hx n
      exact row_finite hF hj
    obtain ⟨b, hb⟩ := finite_bound ((finite_le_nat a).biUnion fun n _ => fr n)
    refine ⟨b, ?_⟩
    apply (hg a).1 _ (union_high hg hf hadd hX a)
    intro i hi
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi.1
    have hna : a < n := by
      by_contra h
      have hh := hb i (mem_iUnion₂.mpr ⟨n, Nat.le_of_not_gt h, hn⟩)
      exact (not_lt_of_ge hi.2) hh
    obtain ⟨k, t, ht, hFi⟩ := mem_iUnion.mp hn
    have he : a+1+(n-(a+1)) = n := by omega
    exact mem_iUnion.mpr ⟨n-(a+1), by rw [he]; exact (hs n _ hFi).1⟩

theorem all_pi_reduce {I : Order.Ideal (Set ℕ)} {K : ℕ → Family}
    (hg : ∀ n, Good I (K n))
    (hadd : ∀ n, ∀ A ∈ K (n+1), ∀ B ∈ K (n+1), A ∪ B ∈ K n)
    (hrep : ∀ A : Set ℕ, A ∈ I ↔ ∀ n, ∃ m, tail m A ∈ K n)
    (hf : ∀ A : Set ℕ, A.Finite → A ∈ I)
    (hn : ¬ IsGδ {x : Bits | support x ∈ I}ᶜ)
    (A : Set Baire) (hA : OMA.S_mo_218510.IsPi03 A) :
    ∃ f : Baire → Bits, Continuous f ∧ f ⁻¹' {x : Bits | support x ∈ I} = A := by
  classical
  obtain ⟨B, hB, he⟩ := hA
  choose U hU hUf using fun n => isGδ_iff_eq_iInter_nat.mp (hB n)
  let C (n j : ℕ) := (U n j)ᶜ
  obtain ⟨f, hfc, hfr⟩ := reduce_closed_rows hg hadd hrep hf hn C (fun n j => (hU n j).isClosed_compl)
  refine ⟨f, hfc, ?_⟩
  ext x
  change support (f x) ∈ I ↔ x ∈ A
  rw [hfr, he]
  simp only [mem_iInter]
  apply forall_congr'
  intro n
  have hBn : B n = ⋃ j, C n j := by
    rw [← compl_compl (B n), hUf n, compl_iInter]
  rw [hBn, mem_iUnion]

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218510.main) := by
  classical
  intro h
  obtain ⟨I, _, hfin, hp, ⟨f, hf, he⟩, hn, hnc⟩ := h
  have hr (x : Baire) : support (f x) ∈ I := by
    have hx : f x ∈ Set.range f := Set.mem_range_self x
    rw [he] at hx
    exact hx
  have hs (A : Set ℕ) (hA : A ∈ I) : ∃ x, support (f x) = A := by
    have hh : bits A ∈ Set.range f := by
      rw [he]
      change support (bits A) ∈ I
      simpa only [support_bits] using hA
    obtain ⟨x, hx⟩ := hh
    exact ⟨x, by rw [hx, support_bits]⟩
  obtain ⟨K, hK, hadd, hrep⟩ := good_sequence I hf hr hs hfin hp
  exact hnc ⟨pi_of_seq hK hrep, all_pi_reduce hK hadd hrep hfin hn⟩
