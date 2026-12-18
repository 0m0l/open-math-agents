import OMAReductions.R_arxiv_2408_12441_R1

-- Step arxiv-2408.12441.R1.H1: hypothesis H1 of reduction arxiv-2408.12441.R1
-- Credit: @Balllvin
-- Realizing every finite group G as N_{S_n}(H) / H for all sufficiently large n
-- (Entin–Tsang, arXiv:2408.07133).

namespace EntinTsang

open scoped Classical

section Core

variable (G : Type) [Group G] [Fintype G]
variable (k : G → ℕ) (hk_ge : ∀ d : G, 5 ≤ k d) (hk_inj : Function.Injective k)

/-- The finite ground set on which `H0` acts. -/
abbrev Pt : Type :=
  (G × Fin 3) ⊕
  (G × Fin 4) ⊕
  (G × (d : G) × Fin (k d)) ⊕
  (G × Fin 3 × Fin 4) ⊕
  (G × (d : G) × Fin 3 × Fin 4 × Fin (k d))

abbrev ptU (x : G) (a : Fin 3) : Pt G k := Sum.inl (x, a)
abbrev ptV (x : G) (b : Fin 4) : Pt G k := Sum.inr (Sum.inl (x, b))
abbrev ptQ (x d : G) (c : Fin (k d)) : Pt G k := Sum.inr (Sum.inr (Sum.inl (x, ⟨d, c⟩)))
abbrev ptT (x : G) (a : Fin 3) (b : Fin 4) : Pt G k := Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, a, b))))
abbrev ptW (x d : G) (a : Fin 3) (b : Fin 4) (c : Fin (k d)) : Pt G k :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, ⟨d, a, b, c⟩))))

/-- Orbit labels for `H0` acting on `Pt G k`. -/
inductive OrbIdx : Type
  | U (x : G)
  | V (x : G)
  | Q (x d : G)
  | T (x : G)
  | W (x d : G)

def orbOf : Pt G k → OrbIdx G
  | Sum.inl (x, _) => .U x
  | Sum.inr (Sum.inl (x, _)) => .V x
  | Sum.inr (Sum.inr (Sum.inl (x, ⟨d, _⟩))) => .Q x d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, _, _)))) => .T x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, ⟨d, _, _, _⟩)))) => .W x d

/-- Parameter group for `H0`. -/
abbrev Param : Type :=
  (G → Equiv.Perm (Fin 3)) × (G → Equiv.Perm (Fin 4)) × ((x d : G) → Equiv.Perm (Fin (k d)))

def actFun (p : Param G k) : Pt G k → Pt G k
  | Sum.inl (x, a) => ptU G k x (p.1 x a)
  | Sum.inr (Sum.inl (x, b)) => ptV G k x (p.2.1 x b)
  | Sum.inr (Sum.inr (Sum.inl (x, ⟨d, c⟩))) => ptQ G k x d (p.2.2 x d c)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, a, b)))) => ptT G k x (p.1 x a) (p.2.1 x b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, ⟨d, a, b, c⟩)))) =>
      ptW G k x d (p.1 x a) (p.2.1 (x * d) b) (p.2.2 x d c)

lemma actFun_one (z : Pt G k) : actFun G k 1 z = z := by
  rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;> rfl

lemma actFun_mul (p q : Param G k) (z : Pt G k) :
    actFun G k (p * q) z = actFun G k p (actFun G k q z) := by
  rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;> rfl

def actPerm (p : Param G k) : Equiv.Perm (Pt G k) where
  toFun := actFun G k p
  invFun := actFun G k p⁻¹
  left_inv z := by rw [← actFun_mul, inv_mul_cancel, actFun_one]
  right_inv z := by rw [← actFun_mul, mul_inv_cancel, actFun_one]

def embed : Param G k →* Equiv.Perm (Pt G k) where
  toFun := actPerm G k
  map_one' := by ext z; exact actFun_one G k z
  map_mul' p q := by ext z; exact actFun_mul G k p q z

def H0 : Subgroup (Equiv.Perm (Pt G k)) := (embed G k).range

lemma orbOf_embed (p : Param G k) (z : Pt G k) : orbOf G k (embed G k p z) = orbOf G k z := by
  rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;> rfl

lemma orbOf_mem_H0 {h : Equiv.Perm (Pt G k)} (hh : h ∈ H0 G k) (z : Pt G k) :
    orbOf G k (h z) = orbOf G k z := by
  obtain ⟨p, rfl⟩ := hh
  exact orbOf_embed G k p z

/-- `H0` acts transitively on each fiber of `orbOf`. -/
lemma exists_H0_map_of_orbOf_eq {z₁ z₂ : Pt G k} (h : orbOf G k z₁ = orbOf G k z₂) :
    ∃ f ∈ H0 G k, f z₁ = z₂ := by
  rcases z₁ with ⟨x₁, a₁⟩ | ⟨x₁, b₁⟩ | ⟨x₁, d₁, c₁⟩ | ⟨x₁, a₁, b₁⟩ | ⟨x₁, d₁, a₁, b₁, c₁⟩ <;>
  rcases z₂ with ⟨x₂, a₂⟩ | ⟨x₂, b₂⟩ | ⟨x₂, d₂, c₂⟩ | ⟨x₂, a₂, b₂⟩ | ⟨x₂, d₂, a₂, b₂, c₂⟩ <;>
  simp [orbOf] at h
  · rcases h with rfl
    refine ⟨embed G k (fun x => if x = x₁ then Equiv.swap a₁ a₂ else 1, 1, 1), ⟨_, rfl⟩, ?_⟩
    simp [embed, actPerm, actFun]
  · rcases h with rfl
    refine ⟨embed G k (1, fun x => if x = x₁ then Equiv.swap b₁ b₂ else 1, 1), ⟨_, rfl⟩, ?_⟩
    simp [embed, actPerm, actFun]
  · rcases h with ⟨rfl, rfl⟩
    refine ⟨embed G k (1, 1, fun x d => if h' : x = x₁ ∧ d = d₁ then
      h'.2 ▸ Equiv.swap c₁ c₂ else 1), ⟨_, rfl⟩, ?_⟩
    simp [embed, actPerm, actFun]
  · rcases h with rfl
    refine ⟨embed G k (fun x => if x = x₁ then Equiv.swap a₁ a₂ else 1,
      fun x => if x = x₁ then Equiv.swap b₁ b₂ else 1, 1), ⟨_, rfl⟩, ?_⟩
    simp [embed, actPerm, actFun]
  · rcases h with ⟨rfl, rfl⟩
    refine ⟨embed G k (fun x => if x = x₁ then Equiv.swap a₁ a₂ else 1,
      fun y => if y = x₁ * d₁ then Equiv.swap b₁ b₂ else 1,
      fun x d => if h' : x = x₁ ∧ d = d₁ then h'.2 ▸ Equiv.swap c₁ c₂ else 1), ⟨_, rfl⟩, ?_⟩
    simp [embed, actPerm, actFun]

/-- Every orbit index has a representative point. -/
def rep (o : OrbIdx G) : Pt G k :=
  match o with
  | .U x => ptU G k x 0
  | .V x => ptV G k x 0
  | .Q x d => ptQ G k x d ⟨0, by have := hk_ge d; omega⟩
  | .T x => ptT G k x 0 0
  | .W x d => ptW G k x d 0 0 ⟨0, by have := hk_ge d; omega⟩

lemma orbOf_rep (o : OrbIdx G) : orbOf G k (rep G k hk_ge o) = o := by
  cases o <;> rfl

/-- Any normalizer element respects `orbOf`. -/
lemma orbOf_norm_eq {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))))
    {z₁ z₂ : Pt G k} (h : orbOf G k z₁ = orbOf G k z₂) :
    orbOf G k (σ z₁) = orbOf G k (σ z₂) := by
  obtain ⟨f, hf, rfl⟩ := exists_H0_map_of_orbOf_eq G k h
  have hconj : σ * f * σ⁻¹ ∈ H0 G k :=
    (Subgroup.mem_normalizer_iff.mp hσ f).mp hf
  have := orbOf_mem_H0 G k hconj (σ z₁)
  simpa [Equiv.Perm.mul_apply] using this.symm

def orbPerm {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) :
    Equiv.Perm (OrbIdx G) where
  toFun o := orbOf G k (σ (rep G k hk_ge o))
  invFun o := orbOf G k (σ⁻¹ (rep G k hk_ge o))
  left_inv o := by
    have hσ' : σ⁻¹ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) :=
      Subgroup.inv_mem _ hσ
    have := orbOf_norm_eq G k hσ' (orbOf_rep G k hk_ge (orbOf G k (σ (rep G k hk_ge o))))
    simpa [orbOf_rep] using this
  right_inv o := by
    have := orbOf_norm_eq G k hσ (orbOf_rep G k hk_ge (orbOf G k (σ⁻¹ (rep G k hk_ge o))))
    simpa [orbOf_rep] using this

lemma orbOf_apply_norm {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (z : Pt G k) :
    orbOf G k (σ z) = orbPerm G k hk_ge hσ (orbOf G k z) :=
  orbOf_norm_eq G k hσ (orbOf_rep G k hk_ge (orbOf G k z)).symm

/-- Fiber of `orbOf` as a `Finset`. -/
noncomputable def fiber (o : OrbIdx G) : Finset (Pt G k) :=
  Finset.univ.filter (fun z => orbOf G k z = o)

@[simp] lemma mem_fiber {o : OrbIdx G} {z : Pt G k} :
    z ∈ fiber G k o ↔ orbOf G k z = o := by
  simp [fiber]

lemma card_fiber_orbPerm {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (o : OrbIdx G) :
    (fiber G k (orbPerm G k hk_ge hσ o)).card = (fiber G k o).card := by
  refine Finset.card_bij (fun z _ => σ⁻¹ z) ?_ ?_ ?_
  · intro z hz
    rw [mem_fiber] at hz ⊢
    apply (orbPerm G k hk_ge hσ).injective
    rw [← orbOf_apply_norm G k hk_ge hσ]
    simpa using hz
  · intro z₁ _ z₂ _ h; exact σ⁻¹.injective h
  · intro z hz
    rw [mem_fiber] at hz
    refine ⟨σ z, ?_, by simp⟩
    rw [mem_fiber, orbOf_apply_norm G k hk_ge hσ, hz]

lemma card_fiber_U (x : G) : (fiber G k (.U x)).card = 3 := by
  have h : fiber G k (.U x) = Finset.univ.image (ptU G k x) := by
    ext z
    rw [mem_fiber, Finset.mem_image]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf, ptU]
    exact eq_comm
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa [ptU] using hab)]
  simp

lemma card_fiber_V (x : G) : (fiber G k (.V x)).card = 4 := by
  have h : fiber G k (.V x) = Finset.univ.image (ptV G k x) := by
    ext z
    rw [mem_fiber, Finset.mem_image]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf, ptV]
    exact eq_comm
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa [ptV] using hab)]
  simp

lemma card_fiber_Q (x d : G) : (fiber G k (.Q x d)).card = k d := by
  have h : fiber G k (.Q x d) = Finset.univ.image (ptQ G k x d) := by
    ext z
    rw [mem_fiber, Finset.mem_image]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d', c⟩ | ⟨y, a, b⟩ | ⟨y, d', a, b, c⟩ <;>
    simp [orbOf, ptQ]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, c, HEq.rfl⟩
    · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa [ptQ] using hab)]
  simp

lemma card_fiber_T (x : G) : (fiber G k (.T x)).card = 12 := by
  have h : fiber G k (.T x) = Finset.univ.image (fun p : Fin 3 × Fin 4 => ptT G k x p.1 p.2) := by
    ext z
    rw [mem_fiber, Finset.mem_image]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf, ptT]
    exact eq_comm
  rw [h, Finset.card_image_of_injective _ (fun p q hpq => by
    cases p; cases q; simpa [ptT] using hpq)]
  simp

lemma card_fiber_W (x d : G) : (fiber G k (.W x d)).card = 12 * k d := by
  have h : fiber G k (.W x d) =
      Finset.univ.image (fun p : (Fin 3 × Fin 4) × Fin (k d) => ptW G k x d p.1.1 p.1.2 p.2) := by
    ext z
    rw [mem_fiber, Finset.mem_image]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d', c⟩ | ⟨y, a, b⟩ | ⟨y, d', a, b, c⟩ <;>
    simp [orbOf, ptW]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, a, b, c, HEq.rfl⟩
    · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun p q hpq => by
    rcases p with ⟨⟨a₁, b₁⟩, c₁⟩; rcases q with ⟨⟨a₂, b₂⟩, c₂⟩
    have h' : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by simpa [ptW] using hpq
    rcases h' with ⟨rfl, rfl, rfl⟩; rfl)]
  simp

/-- `HasTransp o`: some element of `H0` moves exactly 2 points in `fiber o`. -/
def HasTransp (o : OrbIdx G) : Prop :=
  ∃ h ∈ H0 G k, ((fiber G k o).filter (fun z => h z ≠ z)).card = 2

lemma hasTransp_iff_orbPerm {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (o : OrbIdx G) :
    HasTransp G k o ↔ HasTransp G k (orbPerm G k hk_ge hσ o) := by
  suffices key : ∀ {τ : Equiv.Perm (Pt G k)}
      (hτ : τ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (o' : OrbIdx G),
      HasTransp G k o' → HasTransp G k (orbPerm G k hk_ge hτ o') by
    refine ⟨key hσ o, fun h => ?_⟩
    have hσ' : σ⁻¹ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) :=
      Subgroup.inv_mem _ hσ
    have := key hσ' (orbPerm G k hk_ge hσ o) h
    have hcomp : orbPerm G k hk_ge hσ' (orbPerm G k hk_ge hσ o) = o := by
      change orbOf G k (σ⁻¹ (rep G k hk_ge (orbPerm G k hk_ge hσ o))) = o
      have h1 : orbOf G k (rep G k hk_ge (orbPerm G k hk_ge hσ o)) =
          orbOf G k (σ (rep G k hk_ge o)) := orbOf_rep G k hk_ge _
      rw [orbOf_norm_eq G k hσ' h1]
      simpa using orbOf_rep G k hk_ge o
    rwa [hcomp] at this
  intro τ hτ o' ⟨h, hh, hcard⟩
  refine ⟨τ * h * τ⁻¹, (Subgroup.mem_normalizer_iff.mp hτ h).mp hh, ?_⟩
  rw [← hcard]
  refine Finset.card_bij (fun z _ => τ⁻¹ z) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, mem_fiber] at hz ⊢
    refine ⟨?_, fun heq => hz.2 ?_⟩
    · apply (orbPerm G k hk_ge hτ).injective
      rw [← orbOf_apply_norm G k hk_ge hτ]
      simpa using hz.1
    · change τ (h (τ⁻¹ z)) = z
      rw [heq]
      exact Equiv.apply_symm_apply τ z
  · intro z₁ _ z₂ _ heq; exact τ⁻¹.injective heq
  · intro z hz
    rw [Finset.mem_filter, mem_fiber] at hz
    refine ⟨τ z, ?_, by simp⟩
    rw [Finset.mem_filter, mem_fiber]
    refine ⟨by rw [orbOf_apply_norm G k hk_ge hτ, hz.1], ?_⟩
    simp only [Equiv.Perm.mul_apply]
    have : τ⁻¹ (τ z) = z := by simp
    rw [this]
    exact fun heq => hz.2 (τ.injective heq)

lemma hasTransp_U (x : G) : HasTransp G k (.U x) := by
  let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  refine ⟨embed G k (fun y => if y = x then sw else 1, 1, 1), ⟨_, rfl⟩, ?_⟩
  have hset : (fiber G k (.U x)).filter
      (fun z => embed G k (fun y => if y = x then sw else 1, 1, 1) z ≠ z) =
      {ptU G k x 0, ptU G k x 1} := by
    ext z
    rw [Finset.mem_filter, mem_fiber, Finset.mem_insert, Finset.mem_singleton]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf, embed, actPerm, actFun, ptU, sw]
    constructor
    · rintro ⟨rfl, ha⟩
      fin_cases a <;> simp_all [Equiv.swap_apply_def]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hset, Finset.card_pair]
  intro h; simp [ptU] at h

lemma hasTransp_V (x : G) : HasTransp G k (.V x) := by
  let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  refine ⟨embed G k (1, fun y => if y = x then sw else 1, 1), ⟨_, rfl⟩, ?_⟩
  have hset : (fiber G k (.V x)).filter
      (fun z => embed G k (1, fun y => if y = x then sw else 1, 1) z ≠ z) =
      {ptV G k x 0, ptV G k x 1} := by
    ext z
    rw [Finset.mem_filter, mem_fiber, Finset.mem_insert, Finset.mem_singleton]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf, embed, actPerm, actFun, ptV, sw]
    constructor
    · rintro ⟨rfl, hb⟩
      fin_cases b <;> simp_all [Equiv.swap_apply_def]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hset, Finset.card_pair]
  intro h; simp [ptV] at h

lemma hasTransp_Q (hk_ge : ∀ d : G, 5 ≤ k d) (x d : G) : HasTransp G k (.Q x d) := by
  have hd : 2 ≤ k d := by have := hk_ge d; omega
  let c0 : Fin (k d) := ⟨0, by omega⟩
  let c1 : Fin (k d) := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
  let sw : Equiv.Perm (Fin (k d)) := Equiv.swap c0 c1
  let p : Param G k := (1, 1, fun y d' => if h' : y = x ∧ d' = d then h'.2 ▸ sw else 1)
  refine ⟨embed G k p, ⟨p, rfl⟩, ?_⟩
  have hset : (fiber G k (.Q x d)).filter (fun z => embed G k p z ≠ z) =
      {ptQ G k x d c0, ptQ G k x d c1} := by
    ext z
    rw [Finset.mem_filter, mem_fiber, Finset.mem_insert, Finset.mem_singleton]
    rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d', c⟩ | ⟨y, a, b⟩ | ⟨y, d', a, b, c⟩ <;>
    simp [orbOf, embed, actPerm, actFun, ptQ, p]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, hc⟩
      have hc' : sw c ≠ c := by simpa using hc
      by_cases h0 : c = c0
      · left; exact ⟨rfl, rfl, h0 ▸ HEq.rfl⟩
      · by_cases h1 : c = c1
        · right; exact ⟨rfl, rfl, h1 ▸ HEq.rfl⟩
        · exfalso; exact hc' (Equiv.swap_apply_of_ne_of_ne h0 h1)
    · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
      · obtain rfl : c = c0 := eq_of_heq h
        simp [sw, Equiv.swap_apply_left, hc01.symm]
      · obtain rfl : c = c1 := eq_of_heq h
        simp [sw, Equiv.swap_apply_right, hc01]
  rw [hset, Finset.card_pair]
  intro h; exact hc01 (by simpa [ptQ] using h)

lemma not_hasTransp_T (x : G) : ¬ HasTransp G k (.T x) := by
  rintro ⟨_, ⟨p, rfl⟩, hcard⟩
  have hne : ((fiber G k (.T x)).filter (fun z => embed G k p z ≠ z)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_filter, mem_fiber] at hz
  rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d, c⟩ | ⟨y, a, b⟩ | ⟨y, d, a, b, c⟩ <;>
    simp [orbOf] at hz
  rcases hz with ⟨rfl, hmov⟩
  by_cases ha : p.1 y a ≠ a
  · have hsub : (Finset.univ.image (fun b' : Fin 4 => ptT G k y a b')) ⊆
        (fiber G k (.T y)).filter (fun z => embed G k p z ≠ z) := by
      intro w hw
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter, mem_fiber]
      exact ⟨rfl, by simp [embed, actPerm, actFun, ptT, ha]⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ hb => by simpa [ptT] using hb)] at h4
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  · have ha' : p.1 y a = a := not_not.mp ha
    have hb : p.2.1 y b ≠ b := by
      intro hb'
      exact hmov (by simp [embed, actPerm, actFun, ptT, ha', hb'])
    have hsub : (Finset.univ.image (fun a' : Fin 3 => ptT G k y a' b)) ⊆
        (fiber G k (.T y)).filter (fun z => embed G k p z ≠ z) := by
      intro w hw
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter, mem_fiber]
      exact ⟨rfl, by simp [embed, actPerm, actFun, ptT, hb]⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ ha'' => by simpa [ptT] using ha'')] at h3
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    omega

lemma not_hasTransp_W (x d : G) : ¬ HasTransp G k (.W x d) := by
  rintro ⟨_, ⟨p, rfl⟩, hcard⟩
  have hne : ((fiber G k (.W x d)).filter (fun z => embed G k p z ≠ z)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_filter, mem_fiber] at hz
  rcases z with ⟨y, a⟩ | ⟨y, b⟩ | ⟨y, d', c⟩ | ⟨y, a, b⟩ | ⟨y, d', a, b, c⟩ <;>
    simp [orbOf] at hz
  rcases hz with ⟨⟨rfl, rfl⟩, hmov⟩
  by_cases ha : p.1 y a ≠ a
  · have hsub : (Finset.univ.image (fun b' : Fin 4 => ptW G k y d' a b' c)) ⊆
        (fiber G k (.W y d')).filter (fun z => embed G k p z ≠ z) := by
      intro w hw
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter, mem_fiber]
      exact ⟨rfl, by simp [embed, actPerm, actFun, ptW, ha]⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ hb => by simpa [ptW] using hb)] at h4
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  · have ha' : p.1 y a = a := not_not.mp ha
    by_cases hb : p.2.1 (y * d') b ≠ b
    · have hsub : (Finset.univ.image (fun a' : Fin 3 => ptW G k y d' a' b c)) ⊆
          (fiber G k (.W y d')).filter (fun z => embed G k p z ≠ z) := by
        intro w hw
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.mem_filter, mem_fiber]
        exact ⟨rfl, by simp [embed, actPerm, actFun, ptW, hb]⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ ha'' => by simpa [ptW] using ha'')] at h3
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      omega
    · have hb' : p.2.1 (y * d') b = b := not_not.mp hb
      have hc : p.2.2 y d' c ≠ c := by
        intro hc'
        exact hmov (by simp [embed, actPerm, actFun, ptW, ha', hb', hc'])
      have hsub : (Finset.univ.image (fun a' : Fin 3 => ptW G k y d' a' b c)) ⊆
          (fiber G k (.W y d')).filter (fun z => embed G k p z ≠ z) := by
        intro w hw
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.mem_filter, mem_fiber]
        exact ⟨rfl, by simp [embed, actPerm, actFun, ptW, hc]⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ ha'' => by simpa [ptW] using ha'')] at h3
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      omega

/-- Classification of `orbPerm σ` on all 5 orbit types. -/
lemma orbPerm_U {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (x : G) :
    ∃ y : G, orbPerm G k hk_ge hσ (.U x) = .U y := by
  have ht := (hasTransp_iff_orbPerm G k hk_ge hσ (.U x)).mp (hasTransp_U G k x)
  have hc := card_fiber_orbPerm G k hk_ge hσ (.U x)
  rw [card_fiber_U] at hc
  cases ho : orbPerm G k hk_ge hσ (.U x) with
  | U y => exact ⟨y, rfl⟩
  | V y => rw [ho, card_fiber_V] at hc; omega
  | Q y d => rw [ho, card_fiber_Q] at hc; have := hk_ge d; omega
  | T y => rw [ho] at ht; exact (not_hasTransp_T G k y ht).elim
  | W y d => rw [ho] at ht; exact (not_hasTransp_W G k y d ht).elim

lemma orbPerm_V {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (x : G) :
    ∃ y : G, orbPerm G k hk_ge hσ (.V x) = .V y := by
  have ht := (hasTransp_iff_orbPerm G k hk_ge hσ (.V x)).mp (hasTransp_V G k x)
  have hc := card_fiber_orbPerm G k hk_ge hσ (.V x)
  rw [card_fiber_V] at hc
  cases ho : orbPerm G k hk_ge hσ (.V x) with
  | U y => rw [ho, card_fiber_U] at hc; omega
  | V y => exact ⟨y, rfl⟩
  | Q y d => rw [ho, card_fiber_Q] at hc; have := hk_ge d; omega
  | T y => rw [ho] at ht; exact (not_hasTransp_T G k y ht).elim
  | W y d => rw [ho] at ht; exact (not_hasTransp_W G k y d ht).elim

lemma orbPerm_Q (hk_inj : Function.Injective k) {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (x d : G) :
    ∃ y : G, orbPerm G k hk_ge hσ (.Q x d) = .Q y d := by
  have ht := (hasTransp_iff_orbPerm G k hk_ge hσ (.Q x d)).mp (hasTransp_Q G k hk_ge x d)
  have hc := card_fiber_orbPerm G k hk_ge hσ (.Q x d)
  rw [card_fiber_Q] at hc
  cases ho : orbPerm G k hk_ge hσ (.Q x d) with
  | U y => rw [ho, card_fiber_U] at hc; have := hk_ge d; omega
  | V y => rw [ho, card_fiber_V] at hc; have := hk_ge d; omega
  | Q y d' =>
      rw [ho, card_fiber_Q] at hc
      have hd : d' = d := hk_inj hc
      exact ⟨y, by rw [hd]⟩
  | T y => rw [ho] at ht; exact (not_hasTransp_T G k y ht).elim
  | W y d' => rw [ho] at ht; exact (not_hasTransp_W G k y d' ht).elim

lemma orbPerm_T {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (x : G) :
    ∃ y : G, orbPerm G k hk_ge hσ (.T x) = .T y := by
  have ht : ¬ HasTransp G k (orbPerm G k hk_ge hσ (.T x)) := by
    intro h; exact not_hasTransp_T G k x ((hasTransp_iff_orbPerm G k hk_ge hσ (.T x)).mpr h)
  have hc := card_fiber_orbPerm G k hk_ge hσ (.T x)
  rw [card_fiber_T] at hc
  cases ho : orbPerm G k hk_ge hσ (.T x) with
  | U y => rw [ho] at ht; exact (ht (hasTransp_U G k y)).elim
  | V y => rw [ho] at ht; exact (ht (hasTransp_V G k y)).elim
  | Q y d => rw [ho] at ht; exact (ht (hasTransp_Q G k hk_ge y d)).elim
  | T y => exact ⟨y, rfl⟩
  | W y d => rw [ho, card_fiber_W] at hc; have := hk_ge d; omega

lemma orbPerm_W {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (x d : G) :
    ∃ y d' : G, orbPerm G k hk_ge hσ (.W x d) = .W y d' := by
  have ht : ¬ HasTransp G k (orbPerm G k hk_ge hσ (.W x d)) := by
    intro h; exact not_hasTransp_W G k x d ((hasTransp_iff_orbPerm G k hk_ge hσ (.W x d)).mpr h)
  have hc := card_fiber_orbPerm G k hk_ge hσ (.W x d)
  rw [card_fiber_W] at hc
  cases ho : orbPerm G k hk_ge hσ (.W x d) with
  | U y => rw [ho] at ht; exact (ht (hasTransp_U G k y)).elim
  | V y => rw [ho] at ht; exact (ht (hasTransp_V G k y)).elim
  | Q y d' => rw [ho] at ht; exact (ht (hasTransp_Q G k hk_ge y d')).elim
  | T y => rw [ho, card_fiber_T] at hc; have := hk_ge d; omega
  | W y d' => exact ⟨y, d', rfl⟩

/-- Incidence relation: the factor of solo orbit `s` acts nontrivially on orbit `o`. -/
def FactorMoves (s o : OrbIdx G) : Prop :=
  ∃ h ∈ H0 G k, (∀ z : Pt G k, HasTransp G k (orbOf G k z) → orbOf G k z ≠ s → h z = z) ∧
    ∃ z : Pt G k, orbOf G k z = o ∧ h z ≠ z

lemma factorMoves_orbPerm {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) (s o : OrbIdx G)
    (hm : FactorMoves G k s o) :
    FactorMoves G k (orbPerm G k hk_ge hσ s) (orbPerm G k hk_ge hσ o) := by
  obtain ⟨h, hh, hfix, z₀, hz₀, hmov⟩ := hm
  refine ⟨σ * h * σ⁻¹, (Subgroup.mem_normalizer_iff.mp hσ h).mp hh, ?_, σ z₀, ?_, ?_⟩
  · intro z ht hne
    simp only [Equiv.Perm.mul_apply]
    have h1 : orbOf G k (σ⁻¹ z) ≠ s := by
      intro heq
      apply hne
      have := orbOf_apply_norm G k hk_ge hσ (σ⁻¹ z)
      rw [heq] at this
      simpa using this
    have h2 : HasTransp G k (orbOf G k (σ⁻¹ z)) := by
      rw [hasTransp_iff_orbPerm G k hk_ge hσ]
      rw [← orbOf_apply_norm G k hk_ge hσ]
      simpa using ht
    rw [hfix (σ⁻¹ z) h2 h1]
    simp
  · rw [orbOf_apply_norm G k hk_ge hσ, hz₀]
  · simp only [Equiv.Perm.mul_apply]
    have : σ⁻¹ (σ z₀) = z₀ := by simp
    rw [this]
    intro heq; exact hmov (σ.injective heq)

lemma factorMoves_U_T (x y : G) : FactorMoves G k (.U x) (.T y) ↔ y = x := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hfix, z, hz, hmov⟩
    rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d, c⟩ | ⟨z1, a, b⟩ | ⟨z1, d, a, b, c⟩ <;>
      simp [orbOf] at hz
    subst hz
    have hb : p.2.1 z1 b = b := by
      have := hfix (ptV G k z1 b) (by simpa [orbOf] using hasTransp_V G k z1) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptV] using this
    by_contra hne
    have ha : p.1 z1 a = a := by
      have := hfix (ptU G k z1 a) (by simpa [orbOf] using hasTransp_U G k z1) (by simp [orbOf, hne])
      simpa [embed, actPerm, actFun, ptU] using this
    exact hmov (by simp [embed, actPerm, actFun, ptT, ha, hb])
  · rintro rfl
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p : Param G k := (fun z => if z = y then sw else 1, 1, 1)
    refine ⟨embed G k p, ⟨p, rfl⟩, ?_, ptT G k y 0 0, rfl, ?_⟩
    · intro z ht hne
      rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d, c⟩ | ⟨z1, a, b⟩ | ⟨z1, d, a, b, c⟩
      · have hzx : z1 ≠ y := by simpa [orbOf] using hne
        simp [embed, actPerm, actFun, ptU, p, hzx]
      · simp [embed, actPerm, actFun, ptV, p]
      · simp [embed, actPerm, actFun, ptQ, p]
      · exact (not_hasTransp_T G k z1 (by simpa [orbOf] using ht)).elim
      · exact (not_hasTransp_W G k z1 d (by simpa [orbOf] using ht)).elim
    · simp [embed, actPerm, actFun, ptT, p, sw]

lemma factorMoves_V_T (x y : G) : FactorMoves G k (.V x) (.T y) ↔ y = x := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hfix, z, hz, hmov⟩
    rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d, c⟩ | ⟨z1, a, b⟩ | ⟨z1, d, a, b, c⟩ <;>
      simp [orbOf] at hz
    subst hz
    have ha : p.1 z1 a = a := by
      have := hfix (ptU G k z1 a) (by simpa [orbOf] using hasTransp_U G k z1) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptU] using this
    by_contra hne
    have hb : p.2.1 z1 b = b := by
      have := hfix (ptV G k z1 b) (by simpa [orbOf] using hasTransp_V G k z1) (by simp [orbOf, hne])
      simpa [embed, actPerm, actFun, ptV] using this
    exact hmov (by simp [embed, actPerm, actFun, ptT, ha, hb])
  · rintro rfl
    let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let p : Param G k := (1, fun z => if z = y then sw else 1, 1)
    refine ⟨embed G k p, ⟨p, rfl⟩, ?_, ptT G k y 0 0, rfl, ?_⟩
    · intro z ht hne
      rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d, c⟩ | ⟨z1, a, b⟩ | ⟨z1, d, a, b, c⟩
      · simp [embed, actPerm, actFun, ptU, p]
      · have hzx : z1 ≠ y := by simpa [orbOf] using hne
        simp [embed, actPerm, actFun, ptV, p, hzx]
      · simp [embed, actPerm, actFun, ptQ, p]
      · exact (not_hasTransp_T G k z1 (by simpa [orbOf] using ht)).elim
      · exact (not_hasTransp_W G k z1 d (by simpa [orbOf] using ht)).elim
    · simp [embed, actPerm, actFun, ptT, p, sw]

lemma factorMoves_U_W (hk_ge : ∀ d : G, 5 ≤ k d) (x y d : G) :
    FactorMoves G k (.U x) (.W y d) ↔ y = x := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hfix, z, hz, hmov⟩
    rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d', c⟩ | ⟨z1, a, b⟩ | ⟨z1, d', a, b, c⟩ <;>
      simp [orbOf] at hz
    rcases hz with ⟨rfl, rfl⟩
    have hb : p.2.1 (z1 * d') b = b := by
      have := hfix (ptV G k (z1 * d') b) (by simpa [orbOf] using hasTransp_V G k (z1 * d')) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptV] using this
    have hc : p.2.2 z1 d' c = c := by
      have := hfix (ptQ G k z1 d' c) (by simpa [orbOf] using hasTransp_Q G k hk_ge z1 d') (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptQ] using this
    by_contra hne
    have ha : p.1 z1 a = a := by
      have := hfix (ptU G k z1 a) (by simpa [orbOf] using hasTransp_U G k z1) (by simp [orbOf, hne])
      simpa [embed, actPerm, actFun, ptU] using this
    exact hmov (by simp [embed, actPerm, actFun, ptW, ha, hb, hc])
  · rintro rfl
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let p : Param G k := (fun z => if z = y then sw else 1, 1, 1)
    let c0 : Fin (k d) := ⟨0, by have := hk_ge d; omega⟩
    refine ⟨embed G k p, ⟨p, rfl⟩, ?_, ptW G k y d 0 0 c0, rfl, ?_⟩
    · intro z ht hne
      rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d', c⟩ | ⟨z1, a, b⟩ | ⟨z1, d', a, b, c⟩
      · have hzx : z1 ≠ y := by simpa [orbOf] using hne
        simp [embed, actPerm, actFun, ptU, p, hzx]
      · simp [embed, actPerm, actFun, ptV, p]
      · simp [embed, actPerm, actFun, ptQ, p]
      · exact (not_hasTransp_T G k z1 (by simpa [orbOf] using ht)).elim
      · exact (not_hasTransp_W G k z1 d' (by simpa [orbOf] using ht)).elim
    · simp [embed, actPerm, actFun, ptW, p, sw]

lemma factorMoves_V_W (hk_ge : ∀ d : G, 5 ≤ k d) (x y d : G) :
    FactorMoves G k (.V x) (.W y d) ↔ y * d = x := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hfix, z, hz, hmov⟩
    rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d', c⟩ | ⟨z1, a, b⟩ | ⟨z1, d', a, b, c⟩ <;>
      simp [orbOf] at hz
    rcases hz with ⟨rfl, rfl⟩
    have ha : p.1 z1 a = a := by
      have := hfix (ptU G k z1 a) (by simpa [orbOf] using hasTransp_U G k z1) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptU] using this
    have hc : p.2.2 z1 d' c = c := by
      have := hfix (ptQ G k z1 d' c) (by simpa [orbOf] using hasTransp_Q G k hk_ge z1 d') (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptQ] using this
    by_contra hne
    have hb : p.2.1 (z1 * d') b = b := by
      have := hfix (ptV G k (z1 * d') b) (by simpa [orbOf] using hasTransp_V G k (z1 * d')) (by simp [orbOf, hne])
      simpa [embed, actPerm, actFun, ptV] using this
    exact hmov (by simp [embed, actPerm, actFun, ptW, ha, hb, hc])
  · rintro rfl
    let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let p : Param G k := (1, fun z => if z = y * d then sw else 1, 1)
    let c0 : Fin (k d) := ⟨0, by have := hk_ge d; omega⟩
    refine ⟨embed G k p, ⟨p, rfl⟩, ?_, ptW G k y d 0 0 c0, rfl, ?_⟩
    · intro z ht hne
      rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d', c⟩ | ⟨z1, a, b⟩ | ⟨z1, d', a, b, c⟩
      · simp [embed, actPerm, actFun, ptU, p]
      · have hzx : z1 ≠ y * d := by simpa [orbOf] using hne
        simp [embed, actPerm, actFun, ptV, p, hzx]
      · simp [embed, actPerm, actFun, ptQ, p]
      · exact (not_hasTransp_T G k z1 (by simpa [orbOf] using ht)).elim
      · exact (not_hasTransp_W G k z1 d' (by simpa [orbOf] using ht)).elim
    · simp [embed, actPerm, actFun, ptW, p, sw]

lemma factorMoves_Q_W (hk_ge : ∀ d : G, 5 ≤ k d) (x d y d' : G) :
    FactorMoves G k (.Q x d) (.W y d') ↔ y = x ∧ d' = d := by
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hfix, z, hz, hmov⟩
    rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d'', c⟩ | ⟨z1, a, b⟩ | ⟨z1, d'', a, b, c⟩ <;>
      simp [orbOf] at hz
    rcases hz with ⟨rfl, rfl⟩
    have ha : p.1 z1 a = a := by
      have := hfix (ptU G k z1 a) (by simpa [orbOf] using hasTransp_U G k z1) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptU] using this
    have hb : p.2.1 (z1 * d'') b = b := by
      have := hfix (ptV G k (z1 * d'') b) (by simpa [orbOf] using hasTransp_V G k (z1 * d'')) (by simp [orbOf])
      simpa [embed, actPerm, actFun, ptV] using this
    by_contra hne
    have hne' : OrbIdx.Q z1 d'' ≠ OrbIdx.Q x d := by
      intro heq; cases heq; exact hne ⟨rfl, rfl⟩
    have hc : p.2.2 z1 d'' c = c := by
      have := hfix (ptQ G k z1 d'' c) (by simpa [orbOf] using hasTransp_Q G k hk_ge z1 d'') (by simpa [orbOf] using hne')
      simpa [embed, actPerm, actFun, ptQ] using this
    exact hmov (by simp [embed, actPerm, actFun, ptW, ha, hb, hc])
  · rintro ⟨rfl, rfl⟩
    have hd : 2 ≤ k d' := by have := hk_ge d'; omega
    let c0 : Fin (k d') := ⟨0, by omega⟩
    let c1 : Fin (k d') := ⟨1, by omega⟩
    have hc01 : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
    let sw : Equiv.Perm (Fin (k d')) := Equiv.swap c0 c1
    let p : Param G k := (1, 1, fun z1 d1 => if h' : z1 = y ∧ d1 = d' then h'.2 ▸ sw else 1)
    refine ⟨embed G k p, ⟨p, rfl⟩, ?_, ptW G k y d' 0 0 c0, rfl, ?_⟩
    · intro z ht hne
      rcases z with ⟨z1, a⟩ | ⟨z1, b⟩ | ⟨z1, d1, c⟩ | ⟨z1, a, b⟩ | ⟨z1, d1, a, b, c⟩
      · simp [embed, actPerm, actFun, ptU, p]
      · simp [embed, actPerm, actFun, ptV, p]
      · have hzx : ¬ (z1 = y ∧ d1 = d') := by
          rintro ⟨rfl, rfl⟩; exact hne rfl
        simp [embed, actPerm, actFun, ptQ, p, hzx]
      · exact (not_hasTransp_T G k z1 (by simpa [orbOf] using ht)).elim
      · exact (not_hasTransp_W G k z1 d1 (by simpa [orbOf] using ht)).elim
    · simp [embed, actPerm, actFun, ptW, p, sw, Equiv.swap_apply_left, hc01.symm]

/-- Main rigidity theorem for `orbPerm σ`: every normalizer element acts on `OrbIdx G` by left
multiplication by a unique `g : G`. -/
lemma orbPerm_eq_mul_left (hk_inj : Function.Injective k) {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) :
    ∃ g : G,
      (∀ x, orbPerm G k hk_ge hσ (.U x) = .U (g * x)) ∧
      (∀ x, orbPerm G k hk_ge hσ (.V x) = .V (g * x)) ∧
      (∀ x d, orbPerm G k hk_ge hσ (.Q x d) = .Q (g * x) d) ∧
      (∀ x, orbPerm G k hk_ge hσ (.T x) = .T (g * x)) ∧
      (∀ x d, orbPerm G k hk_ge hσ (.W x d) = .W (g * x) d) := by
  choose π hπ using orbPerm_U G k hk_ge hσ
  choose ρ hρ using orbPerm_V G k hk_ge hσ
  choose ψ hψ using orbPerm_Q G k hk_ge hk_inj hσ
  choose τ hτ using orbPerm_T G k hk_ge hσ
  choose ω₁ ω₂ hω using orbPerm_W G k hk_ge hσ
  have hπτ : ∀ x, τ x = π x := fun x => by
    have := factorMoves_orbPerm G k hk_ge hσ (.U x) (.T x) ((factorMoves_U_T G k x x).mpr rfl)
    rw [hπ, hτ, factorMoves_U_T] at this
    exact this
  have hρτ : ∀ x, τ x = ρ x := fun x => by
    have := factorMoves_orbPerm G k hk_ge hσ (.V x) (.T x) ((factorMoves_V_T G k x x).mpr rfl)
    rw [hρ, hτ, factorMoves_V_T] at this
    exact this
  have hπρ : ∀ x, ρ x = π x := fun x => (hρτ x).symm.trans (hπτ x)
  have hω1 : ∀ x d, ω₁ x d = π x := fun x d => by
    have := factorMoves_orbPerm G k hk_ge hσ (.U x) (.W x d) ((factorMoves_U_W G k hk_ge x x d).mpr rfl)
    rw [hπ, hω, factorMoves_U_W G k hk_ge] at this
    exact this
  have hωQ : ∀ x d, ω₁ x d = ψ x d ∧ ω₂ x d = d := fun x d => by
    have := factorMoves_orbPerm G k hk_ge hσ (.Q x d) (.W x d)
      ((factorMoves_Q_W G k hk_ge x d x d).mpr ⟨rfl, rfl⟩)
    rw [hψ, hω, factorMoves_Q_W G k hk_ge] at this
    exact this
  have hmul : ∀ x d, π x * d = π (x * d) := fun x d => by
    have := factorMoves_orbPerm G k hk_ge hσ (.V (x * d)) (.W x d)
      ((factorMoves_V_W G k hk_ge (x * d) x d).mpr rfl)
    rw [hρ, hω, factorMoves_V_W G k hk_ge, hω1, (hωQ x d).2, hπρ] at this
    exact this
  refine ⟨π 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hπ]; congr 1; simpa using (hmul 1 x).symm
  · intro x; rw [hρ, hπρ]; congr 1; simpa using (hmul 1 x).symm
  · intro x d; rw [hψ, ← (hωQ x d).1, hω1]; congr 1; simpa using (hmul 1 x).symm
  · intro x; rw [hτ, hπτ]; congr 1; simpa using (hmul 1 x).symm
  · intro x d; rw [hω, hω1, (hωQ x d).2]; congr 1; simpa using (hmul 1 x).symm

/-- Centralizer of `Perm (Fin m)` for `m ≥ 3` is trivial. -/
lemma perm_centralizer_eq {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (h : ∀ σ : Equiv.Perm (Fin m), σ a = a → σ b = b) : a = b := by
  by_contra hab
  have hab' : b ≠ a := Ne.symm hab
  have hex : ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
    have hcard : ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hlt : ({a, b} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      simp; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c, by simpa [not_or] using hc⟩
  obtain ⟨c, hca, hcb⟩ := hex
  have h1 := h (Equiv.swap b c) (Equiv.swap_apply_of_ne_of_ne hab hca.symm)
  rw [Equiv.swap_apply_left] at h1
  exact hcb h1

/-- Left multiplication by `g` on `Pt G k`. -/
def shiftFun (g : G) : Pt G k → Pt G k
  | Sum.inl (x, a) => ptU G k (g * x) a
  | Sum.inr (Sum.inl (x, b)) => ptV G k (g * x) b
  | Sum.inr (Sum.inr (Sum.inl (x, ⟨d, c⟩))) => ptQ G k (g * x) d c
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, a, b)))) => ptT G k (g * x) a b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (x, ⟨d, a, b, c⟩)))) => ptW G k (g * x) d a b c

def shiftPerm (g : G) : Equiv.Perm (Pt G k) where
  toFun := shiftFun G k g
  invFun := shiftFun G k g⁻¹
  left_inv z := by
    rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;>
    simp [shiftFun]
  right_inv z := by
    rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;>
    simp [shiftFun]

lemma shiftPerm_mem_normalizer (g : G) :
    shiftPerm G k g ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro f
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(fun x => p.1 (g⁻¹ * x), fun x => p.2.1 (g⁻¹ * x), fun x d => p.2.2 (g⁻¹ * x) d), ?_⟩
    ext z
    rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;>
    simp [embed, actPerm, actFun, shiftPerm, shiftFun, Equiv.Perm.mul_apply, mul_assoc]
  · intro hf
    obtain ⟨p, hp⟩ := hf
    refine ⟨(fun x => p.1 (g * x), fun x => p.2.1 (g * x), fun x d => p.2.2 (g * x) d), ?_⟩
    ext z
    have h1 := congrArg (fun τ => (shiftPerm G k g)⁻¹ (τ (shiftPerm G k g z))) hp
    simp only [Equiv.Perm.mul_apply] at h1
    have h2 : (shiftPerm G k g)⁻¹ (shiftPerm G k g (f ((shiftPerm G k g)⁻¹ (shiftPerm G k g z)))) = f z := by
      simp
    rw [h2] at h1
    rw [← h1]
    rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩ <;>
    simp [embed, actPerm, actFun, shiftPerm, shiftFun, mul_assoc]

/-- If `σ ∈ normalizer H0` maps `.U 1` to `.U 1`, then `σ ∈ H0`. -/
lemma mem_H0_of_orbPerm_U_one (hk_inj : Function.Injective k) {σ : Equiv.Perm (Pt G k)}
    (hσ : σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))))
    (h1 : orbPerm G k hk_ge hσ (.U 1) = .U 1) : σ ∈ H0 G k := by
  obtain ⟨g, hU, hV, hQ, hT, hW⟩ := orbPerm_eq_mul_left G k hk_ge hk_inj hσ
  have hg : g = 1 := by
    have := hU 1
    rw [h1, mul_one] at this
    cases this; rfl
  subst hg
  simp only [one_mul] at hU hV hQ hT hW
  have hU_pt : ∀ x a, ∃ a', σ (ptU G k x a) = ptU G k x a' := by
    intro x a
    have ho := orbOf_apply_norm G k hk_ge hσ (ptU G k x a)
    change orbOf G k (σ (ptU G k x a)) = orbPerm G k hk_ge hσ (.U x) at ho
    rw [hU] at ho
    rcases h : σ (ptU G k x a) with ⟨y, a'⟩ | ⟨y, b'⟩ | ⟨y, d', c'⟩ | ⟨y, a', b'⟩ | ⟨y, d', a', b', c'⟩ <;>
      simp [h, orbOf] at ho
    exact ⟨a', by rw [ho]⟩
  have hV_pt : ∀ x b, ∃ b', σ (ptV G k x b) = ptV G k x b' := by
    intro x b
    have ho := orbOf_apply_norm G k hk_ge hσ (ptV G k x b)
    change orbOf G k (σ (ptV G k x b)) = orbPerm G k hk_ge hσ (.V x) at ho
    rw [hV] at ho
    rcases h : σ (ptV G k x b) with ⟨y, a'⟩ | ⟨y, b'⟩ | ⟨y, d', c'⟩ | ⟨y, a', b'⟩ | ⟨y, d', a', b', c'⟩ <;>
      simp [h, orbOf] at ho
    exact ⟨b', by rw [ho]⟩
  have hQ_pt : ∀ x d c, ∃ c', σ (ptQ G k x d c) = ptQ G k x d c' := by
    intro x d c
    have ho := orbOf_apply_norm G k hk_ge hσ (ptQ G k x d c)
    change orbOf G k (σ (ptQ G k x d c)) = orbPerm G k hk_ge hσ (.Q x d) at ho
    rw [hQ] at ho
    rcases h : σ (ptQ G k x d c) with ⟨y, a'⟩ | ⟨y, b'⟩ | ⟨y, d', c'⟩ | ⟨y, a', b'⟩ | ⟨y, d', a', b', c'⟩ <;>
      simp [h, orbOf] at ho
    rcases ho with ⟨rfl, rfl⟩
    exact ⟨c', rfl⟩
  choose αfun hα using hU_pt
  choose βfun hβ using hV_pt
  choose γfun hγ using hQ_pt
  have hα_inj : ∀ x, Function.Injective (αfun x) := fun x a₁ a₂ heq => by
    have := σ.injective ((hα x a₁).trans (by rw [heq]; exact (hα x a₂).symm))
    simpa [ptU] using this
  have hβ_inj : ∀ x, Function.Injective (βfun x) := fun x b₁ b₂ heq => by
    have := σ.injective ((hβ x b₁).trans (by rw [heq]; exact (hβ x b₂).symm))
    simpa [ptV] using this
  have hγ_inj : ∀ x d, Function.Injective (γfun x d) := fun x d c₁ c₂ heq => by
    have := σ.injective ((hγ x d c₁).trans (by rw [heq]; exact (hγ x d c₂).symm))
    simpa [ptQ] using this
  let p : Param G k :=
    (fun x => Equiv.ofBijective (αfun x) (Finite.injective_iff_bijective.mp (hα_inj x)),
     fun x => Equiv.ofBijective (βfun x) (Finite.injective_iff_bijective.mp (hβ_inj x)),
     fun x d => Equiv.ofBijective (γfun x d) (Finite.injective_iff_bijective.mp (hγ_inj x d)))
  let h : Equiv.Perm (Pt G k) := embed G k p
  have hh : h ∈ H0 G k := ⟨p, rfl⟩
  suffices hτ : h⁻¹ * σ = 1 by
    have : σ = h := by rw [← mul_one h, ← hτ, mul_inv_cancel_left]
    rw [this]; exact hh
  let τ := h⁻¹ * σ
  have hτ_norm : τ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.le_normalizer hh)) hσ
  have hτU : ∀ x a, τ (ptU G k x a) = ptU G k x a := fun x a => by
    change h⁻¹ (σ (ptU G k x a)) = ptU G k x a
    rw [hα x a]
    apply h.injective
    exact Equiv.apply_symm_apply h _
  have hτV : ∀ x b, τ (ptV G k x b) = ptV G k x b := fun x b => by
    change h⁻¹ (σ (ptV G k x b)) = ptV G k x b
    rw [hβ x b]
    apply h.injective
    exact Equiv.apply_symm_apply h _
  have hτQ : ∀ x d c, τ (ptQ G k x d c) = ptQ G k x d c := fun x d c => by
    change h⁻¹ (σ (ptQ G k x d c)) = ptQ G k x d c
    rw [hγ x d c]
    apply h.injective
    exact Equiv.apply_symm_apply h _
  have hτinvU : ∀ x a, τ⁻¹ (ptU G k x a) = ptU G k x a := fun x a => by
    apply τ.injective; simp [hτU]
  have hτinvV : ∀ x b, τ⁻¹ (ptV G k x b) = ptV G k x b := fun x b => by
    apply τ.injective; simp [hτV]
  have hτinvQ : ∀ x d c, τ⁻¹ (ptQ G k x d c) = ptQ G k x d c := fun x d c => by
    apply τ.injective; simp [hτQ]
  have hcomm : ∀ q : Param G k, τ * embed G k q = embed G k q * τ := by
    intro q
    have hconj : τ * embed G k q * τ⁻¹ ∈ H0 G k :=
      (Subgroup.mem_normalizer_iff.mp hτ_norm (embed G k q)).mp ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := hconj
    have heq : q' = q := by
      refine Prod.ext (funext fun x => Equiv.ext fun a => ?_)
        (Prod.ext (funext fun x => Equiv.ext fun b => ?_)
          (funext fun x => funext fun d => Equiv.ext fun c => ?_))
      · have := congrArg (fun f => f (ptU G k x a)) hq'
        simp [Equiv.Perm.mul_apply, hτinvU, embed, actPerm, actFun, hτU, ptU] at this
        exact this
      · have := congrArg (fun f => f (ptV G k x b)) hq'
        simp [Equiv.Perm.mul_apply, hτinvV, embed, actPerm, actFun, hτV, ptV] at this
        exact this
      · have := congrArg (fun f => f (ptQ G k x d c)) hq'
        simp [Equiv.Perm.mul_apply, hτinvQ, embed, actPerm, actFun, hτQ, ptQ] at this
        exact this
    have hconj_eq : τ * embed G k q * τ⁻¹ = embed G k q := hq'.symm.trans (by rw [heq])
    calc τ * embed G k q = (τ * embed G k q * τ⁻¹) * τ := by simp [mul_assoc]
      _ = embed G k q * τ := by rw [hconj_eq]
  ext z
  rcases z with ⟨x, a⟩ | ⟨x, b⟩ | ⟨x, d, c⟩ | ⟨x, a, b⟩ | ⟨x, d, a, b, c⟩
  · exact hτU x a
  · exact hτV x b
  · exact hτQ x d c
  · have ho : orbOf G k (τ (ptT G k x a b)) = .T x := by
      change orbOf G k (h⁻¹ (σ (ptT G k x a b))) = .T x
      rw [orbOf_mem_H0 G k (Subgroup.inv_mem _ hh), orbOf_apply_norm G k hk_ge hσ]
      exact hT x
    rcases hz : τ (ptT G k x a b) with ⟨y, a'⟩ | ⟨y, b'⟩ | ⟨y, d', c'⟩ | ⟨y, a', b'⟩ | ⟨y, d', a', b', c'⟩ <;>
      simp [hz, orbOf] at ho
    obtain rfl : y = x := ho
    have ha_eq : a = a' := by
      apply perm_centralizer_eq (by omega : 3 ≤ 3)
      intro π hπ
      have hc := congrArg (fun f => f (ptT G k y a b)) (hcomm (fun w => if w = y then π else 1, 1, 1))
      simp [Equiv.Perm.mul_apply, embed, actPerm, actFun, ptT, hπ, hz] at hc
      exact hc.symm
    have hb_eq : b = b' := by
      apply perm_centralizer_eq (by omega : 3 ≤ 4)
      intro π hπ
      have hc := congrArg (fun f => f (ptT G k y a b)) (hcomm (1, fun w => if w = y then π else 1, 1))
      simp [Equiv.Perm.mul_apply, embed, actPerm, actFun, ptT, hπ, hz] at hc
      exact hc.symm
    simp [ha_eq, hb_eq]
  · have ho : orbOf G k (τ (ptW G k x d a b c)) = .W x d := by
      change orbOf G k (h⁻¹ (σ (ptW G k x d a b c))) = .W x d
      rw [orbOf_mem_H0 G k (Subgroup.inv_mem _ hh), orbOf_apply_norm G k hk_ge hσ]
      exact hW x d
    rcases hz : τ (ptW G k x d a b c) with ⟨y, a'⟩ | ⟨y, b'⟩ | ⟨y, d', c'⟩ | ⟨y, a', b'⟩ | ⟨y, d', a', b', c'⟩ <;>
      simp [hz, orbOf] at ho
    rcases ho with ⟨rfl, rfl⟩
    have ha_eq : a = a' := by
      apply perm_centralizer_eq (by omega : 3 ≤ 3)
      intro π hπ
      have hc := congrArg (fun f => f (ptW G k y d' a b c)) (hcomm (fun w => if w = y then π else 1, 1, 1))
      simp [Equiv.Perm.mul_apply, embed, actPerm, actFun, ptW, hπ, hz] at hc
      exact hc.symm
    have hb_eq : b = b' := by
      apply perm_centralizer_eq (by omega : 3 ≤ 4)
      intro π hπ
      have hc := congrArg (fun f => f (ptW G k y d' a b c)) (hcomm (1, fun w => if w = y * d' then π else 1, 1))
      simp [Equiv.Perm.mul_apply, embed, actPerm, actFun, ptW, hπ, hz] at hc
      exact hc.symm
    have hc_eq : c = c' := by
      apply perm_centralizer_eq (by have := hk_ge d'; omega)
      intro π hπ
      have hc := congrArg (fun f => f (ptW G k y d' a b c))
        (hcomm (1, 1, fun w d1 => if h' : w = y ∧ d1 = d' then h'.2 ▸ π else 1))
      simp [Equiv.Perm.mul_apply, embed, actPerm, actFun, ptW, hπ, hz] at hc
      exact hc.symm
    simp [ha_eq, hb_eq, hc_eq]

/-- The surjective homomorphism `normalizer H0 →* G`. -/
noncomputable def phiH0 (hk_inj : Function.Injective k) :
    Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) →* G where
  toFun σ := Classical.choose (orbPerm_U G k hk_ge σ.2 1)
  map_one' := by
    have hspec := Classical.choose_spec
      (orbPerm_U G k hk_ge (1 : Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))).2 1)
    have h1 : orbPerm G k hk_ge
        (1 : Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))).2 (.U 1) = .U 1 := by
      change orbOf G k ((1 : Equiv.Perm (Pt G k)) (rep G k hk_ge (.U 1))) = .U 1
      simp [orbOf_rep]
    exact OrbIdx.U.inj (hspec.symm.trans h1)
  map_mul' σ₁ σ₂ := by
    have h1 := Classical.choose_spec (orbPerm_U G k hk_ge σ₁.2 1)
    have h2 := Classical.choose_spec (orbPerm_U G k hk_ge σ₂.2 1)
    have h12 := Classical.choose_spec (orbPerm_U G k hk_ge (σ₁ * σ₂).2 1)
    obtain ⟨g₁, hg₁, -⟩ := orbPerm_eq_mul_left G k hk_ge hk_inj σ₁.2
    have hEq1 : Classical.choose (orbPerm_U G k hk_ge σ₁.2 1) = g₁ := by
      have := hg₁ 1; rw [mul_one] at this
      exact OrbIdx.U.inj (h1.symm.trans this)
    have hcomp : orbPerm G k hk_ge (σ₁ * σ₂).2 (.U 1) =
        orbPerm G k hk_ge σ₁.2 (orbPerm G k hk_ge σ₂.2 (.U 1)) := by
      change orbOf G k ((σ₁.1 * σ₂.1) (rep G k hk_ge (.U 1))) = _
      rw [Equiv.Perm.mul_apply, orbOf_apply_norm G k hk_ge σ₁.2]
      rfl
    have heq : OrbIdx.U (Classical.choose (orbPerm_U G k hk_ge (σ₁ * σ₂).2 1)) =
        OrbIdx.U (Classical.choose (orbPerm_U G k hk_ge σ₁.2 1) *
          Classical.choose (orbPerm_U G k hk_ge σ₂.2 1)) := by
      calc OrbIdx.U (Classical.choose (orbPerm_U G k hk_ge (σ₁ * σ₂).2 1))
          = orbPerm G k hk_ge (σ₁ * σ₂).2 (.U 1) := h12.symm
        _ = orbPerm G k hk_ge σ₁.2 (orbPerm G k hk_ge σ₂.2 (.U 1)) := hcomp
        _ = orbPerm G k hk_ge σ₁.2 (.U (Classical.choose (orbPerm_U G k hk_ge σ₂.2 1))) :=
            congrArg (orbPerm G k hk_ge σ₁.2) h2
        _ = .U (g₁ * Classical.choose (orbPerm_U G k hk_ge σ₂.2 1)) := hg₁ _
        _ = .U (Classical.choose (orbPerm_U G k hk_ge σ₁.2 1) *
              Classical.choose (orbPerm_U G k hk_ge σ₂.2 1)) := by rw [hEq1]
    exact OrbIdx.U.inj heq

lemma phiH0_shiftPerm (hk_inj : Function.Injective k) (g : G) :
    phiH0 G k hk_ge hk_inj ⟨shiftPerm G k g, shiftPerm_mem_normalizer G k g⟩ = g := by
  have hspec := Classical.choose_spec (orbPerm_U G k hk_ge (shiftPerm_mem_normalizer G k g) 1)
  have hval : orbPerm G k hk_ge (shiftPerm_mem_normalizer G k g) (.U 1) = .U g := by
    change orbOf G k (shiftPerm G k g (ptU G k 1 0)) = .U g
    simp [shiftPerm, shiftFun, ptU, orbOf]
  exact OrbIdx.U.inj (hspec.symm.trans hval)

lemma phiH0_ker (hk_inj : Function.Injective k) :
    (phiH0 G k hk_ge hk_inj).ker =
      (H0 G k).subgroupOf (Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k)))) := by
  ext σ
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hker
    have hspec := Classical.choose_spec (orbPerm_U G k hk_ge σ.2 1)
    change Classical.choose (orbPerm_U G k hk_ge σ.2 1) = 1 at hker
    rw [hker] at hspec
    exact mem_H0_of_orbPerm_U_one G k hk_ge hk_inj σ.2 hspec
  · intro hH
    have hspec := Classical.choose_spec (orbPerm_U G k hk_ge σ.2 1)
    have hval : orbPerm G k hk_ge σ.2 (.U 1) = .U 1 := by
      change orbOf G k (σ.1 (rep G k hk_ge (.U 1))) = .U 1
      rw [orbOf_mem_H0 G k hH, orbOf_rep]
    exact OrbIdx.U.inj (hspec.symm.trans hval)

/-- Padding construction: `H0 × Perm (Fin r)` inside `Perm (Pt G k ⊕ Fin r)`. -/
def sumCongrHom (r : ℕ) :
    Equiv.Perm (Pt G k) × Equiv.Perm (Fin r) →* Equiv.Perm (Pt G k ⊕ Fin r) where
  toFun p := Equiv.sumCongr p.1 p.2
  map_one' := by ext (z | j) <;> rfl
  map_mul' p q := by ext (z | j) <;> rfl

def Hext (r : ℕ) : Subgroup (Equiv.Perm (Pt G k ⊕ Fin r)) :=
  Subgroup.map (sumCongrHom G k r) ((H0 G k).prod ⊤)

lemma mem_Hext_iff {r : ℕ} {f : Equiv.Perm (Pt G k ⊕ Fin r)} :
    f ∈ Hext G k r ↔ ∃ h ∈ H0 G k, ∃ τ : Equiv.Perm (Fin r), f = Equiv.sumCongr h τ := by
  simp only [Hext, Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_top, and_true, Prod.exists]
  constructor
  · rintro ⟨h, τ, hh, rfl⟩; exact ⟨h, hh, τ, rfl⟩
  · rintro ⟨h, hh, τ, rfl⟩; exact ⟨h, τ, hh, rfl⟩

lemma norm_Hext_preserves_inr {r : ℕ} (hr : Fintype.card (Pt G k) < r)
    {σ : Equiv.Perm (Pt G k ⊕ Fin r)}
    (hσ : σ ∈ Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))))
    (j : Fin r) : ∃ j' : Fin r, σ (Sum.inr j) = Sum.inr j' := by
  by_contra h
  cases hσj : σ (Sum.inr j) with
  | inr j' => exact h ⟨j', hσj⟩
  | inl z₀ =>
    have hall : ∀ i : Fin r, ∃ z : Pt G k, σ (Sum.inr i) = Sum.inl z := by
      intro i
      let f : Equiv.Perm (Pt G k ⊕ Fin r) := Equiv.sumCongr 1 (Equiv.swap j i)
      have hf : f ∈ Hext G k r := (mem_Hext_iff G k).mpr ⟨1, Subgroup.one_mem _, Equiv.swap j i, rfl⟩
      have hconj : σ * f * σ⁻¹ ∈ Hext G k r := (Subgroup.mem_normalizer_iff.mp hσ f).mp hf
      obtain ⟨h₀, _, τ₀, hEq⟩ := (mem_Hext_iff G k).mp hconj
      have heval := congrArg (fun g => g (Sum.inl z₀)) hEq
      have hLHS : (σ * f * σ⁻¹) (Sum.inl z₀) = σ (Sum.inr i) := by
        simp only [Equiv.Perm.mul_apply]
        have hinv : σ⁻¹ (Sum.inl z₀) = Sum.inr j := by
          apply σ.injective; simp [hσj]
        rw [hinv]
        simp [f]
      rw [hLHS] at heval
      exact ⟨h₀ z₀, heval⟩
    choose φ hφ using hall
    have hφ_inj : Function.Injective φ := fun i₁ i₂ heq => by
      have := σ.injective ((hφ i₁).trans (by rw [heq]; exact (hφ i₂).symm))
      simpa using this
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_fin] at hle
    omega

lemma norm_Hext_preserves_inl {r : ℕ} (hr : Fintype.card (Pt G k) < r)
    {σ : Equiv.Perm (Pt G k ⊕ Fin r)}
    (hσ : σ ∈ Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))))
    (z : Pt G k) : ∃ z' : Pt G k, σ (Sum.inl z) = Sum.inl z' := by
  cases hσz : σ (Sum.inl z) with
  | inl z' => exact ⟨z', rfl⟩
  | inr j =>
    have hσ' : σ⁻¹ ∈ Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) :=
      Subgroup.inv_mem _ hσ
    obtain ⟨j', hj'⟩ := norm_Hext_preserves_inr G k hr hσ' j
    have : σ⁻¹ (Sum.inr j) = Sum.inl z := by
      apply σ.injective; simp [hσz]
    rw [this] at hj'
    cases hj'

/-- Restriction of `σ ∈ normalizer (Hext r)` to `Pt G k`. -/
noncomputable def restrictLeft {r : ℕ} (hr : Fintype.card (Pt G k) < r)
    (σ : Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r)))) :
    Equiv.Perm (Pt G k) where
  toFun z := Classical.choose (norm_Hext_preserves_inl G k hr σ.2 z)
  invFun z := Classical.choose (norm_Hext_preserves_inl G k hr (Subgroup.inv_mem _ σ.2) z)
  left_inv z := by
    have h1 := Classical.choose_spec (norm_Hext_preserves_inl G k hr σ.2 z)
    have h2 := Classical.choose_spec (norm_Hext_preserves_inl G k hr (Subgroup.inv_mem _ σ.2)
      (Classical.choose (norm_Hext_preserves_inl G k hr σ.2 z)))
    have h3 : (σ.1)⁻¹ (σ.1 (Sum.inl z)) = Sum.inl z := Equiv.symm_apply_apply σ.1 _
    rw [h1, h2] at h3
    exact Sum.inl.inj h3
  right_inv z := by
    have h1 := Classical.choose_spec (norm_Hext_preserves_inl G k hr (Subgroup.inv_mem _ σ.2) z)
    have h2 := Classical.choose_spec (norm_Hext_preserves_inl G k hr σ.2
      (Classical.choose (norm_Hext_preserves_inl G k hr (Subgroup.inv_mem _ σ.2) z)))
    have h3 : σ.1 ((σ.1)⁻¹ (Sum.inl z)) = Sum.inl z := Equiv.apply_symm_apply σ.1 _
    rw [h1, h2] at h3
    exact Sum.inl.inj h3

lemma restrictLeft_spec {r : ℕ} (hr : Fintype.card (Pt G k) < r)
    (σ : Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r)))) (z : Pt G k) :
    σ.1 (Sum.inl z) = Sum.inl (restrictLeft G k hr σ z) :=
  Classical.choose_spec (norm_Hext_preserves_inl G k hr σ.2 z)

lemma restrictLeft_mem_normalizer {r : ℕ} (hr : Fintype.card (Pt G k) < r)
    (σ : Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r)))) :
    restrictLeft G k hr σ ∈ Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro f
  constructor
  · intro hf
    have hfext : Equiv.sumCongr f (1 : Equiv.Perm (Fin r)) ∈ Hext G k r :=
      (mem_Hext_iff G k).mpr ⟨f, hf, 1, rfl⟩
    have hconj := (Subgroup.mem_normalizer_iff.mp σ.2 _).mp hfext
    obtain ⟨h₀, hh₀, τ₀, hEq⟩ := (mem_Hext_iff G k).mp hconj
    have heq : restrictLeft G k hr σ * f * (restrictLeft G k hr σ)⁻¹ = h₀ := by
      ext z
      have hz := congrArg (fun g => g (Sum.inl z)) hEq
      have hinv : (σ.1)⁻¹ (Sum.inl z) = Sum.inl ((restrictLeft G k hr σ)⁻¹ z) := by
        apply σ.1.injective
        rw [restrictLeft_spec G k hr σ]
        simp
      simp only [Equiv.Perm.mul_apply, hinv, Equiv.sumCongr_apply, Sum.map_inl] at hz
      rw [restrictLeft_spec G k hr σ] at hz
      exact Sum.inl.inj hz
    rwa [heq]
  · intro hfconj
    have hfext : Equiv.sumCongr (restrictLeft G k hr σ * f * (restrictLeft G k hr σ)⁻¹)
        (1 : Equiv.Perm (Fin r)) ∈ Hext G k r :=
      (mem_Hext_iff G k).mpr ⟨_, hfconj, 1, rfl⟩
    have hσ' : (σ.1)⁻¹ ∈ Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) :=
      Subgroup.inv_mem _ σ.2
    have hconj := (Subgroup.mem_normalizer_iff.mp hσ' _).mp hfext
    obtain ⟨h₀, hh₀, τ₀, hEq⟩ := (mem_Hext_iff G k).mp hconj
    have heq : f = h₀ := by
      ext z
      have hz := congrArg (fun g => g (Sum.inl z)) hEq
      simp only [Equiv.Perm.mul_apply, inv_inv, restrictLeft_spec G k hr σ,
        Equiv.sumCongr_apply, Sum.map_inl] at hz
      have hsimp : ((restrictLeft G k hr σ)⁻¹ (restrictLeft G k hr σ z)) = z := by simp
      rw [hsimp] at hz
      have hinv : (σ.1)⁻¹ (Sum.inl (restrictLeft G k hr σ (f z))) = Sum.inl (f z) := by
        apply σ.1.injective
        rw [restrictLeft_spec G k hr σ]
        simp
      rw [hinv] at hz
      exact Sum.inl.inj hz
    rwa [heq]

noncomputable def restrictHom {r : ℕ} (hr : Fintype.card (Pt G k) < r) :
    Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) →*
    Subgroup.normalizer (H0 G k : Set (Equiv.Perm (Pt G k))) where
  toFun σ := ⟨restrictLeft G k hr σ, restrictLeft_mem_normalizer G k hr σ⟩
  map_one' := by
    apply Subtype.ext; ext z
    have h := restrictLeft_spec G k hr 1 z
    exact (Sum.inl.inj h).symm
  map_mul' σ₁ σ₂ := by
    apply Subtype.ext; ext z
    have h12 := restrictLeft_spec G k hr (σ₁ * σ₂) z
    have h2 := restrictLeft_spec G k hr σ₂ z
    have h1 := restrictLeft_spec G k hr σ₁ (restrictLeft G k hr σ₂ z)
    apply Sum.inl.inj
    change Sum.inl (restrictLeft G k hr (σ₁ * σ₂) z) =
      Sum.inl (restrictLeft G k hr σ₁ (restrictLeft G k hr σ₂ z))
    rw [← h12, ← h1, ← h2]
    rfl

theorem exists_Hext_quotient_iso (hk_ge : ∀ d : G, 5 ≤ k d) (hk_inj : Function.Injective k) {r : ℕ}
    (hr : Fintype.card (Pt G k) < r) :
    Nonempty ((Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) ⧸
      (Hext G k r).subgroupOf
        (Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))))) ≃* G) := by
  let Φ : Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) →* G :=
    (phiH0 G k hk_ge hk_inj).comp (restrictHom G k hr)
  have hsurj : Function.Surjective Φ := by
    intro g
    have hmem : Equiv.sumCongr (shiftPerm G k g) (1 : Equiv.Perm (Fin r)) ∈
        Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r))) := by
      rw [Subgroup.mem_normalizer_iff]
      intro f
      constructor
      · intro hf
        obtain ⟨h, hh, τ, rfl⟩ := (mem_Hext_iff G k).mp hf
        have h' : shiftPerm G k g * h * (shiftPerm G k g)⁻¹ ∈ H0 G k :=
          (Subgroup.mem_normalizer_iff.mp (shiftPerm_mem_normalizer G k g) h).mp hh
        refine (mem_Hext_iff G k).mpr ⟨_, h', τ, ?_⟩
        ext (z | j) <;> simp
      · intro hf
        obtain ⟨h, hh, τ, hEq⟩ := (mem_Hext_iff G k).mp hf
        have h' : (shiftPerm G k g)⁻¹ * h * shiftPerm G k g ∈ H0 G k := by
          have := Subgroup.inv_mem _ (shiftPerm_mem_normalizer G k g)
          have h1 := (Subgroup.mem_normalizer_iff.mp this h).mp hh
          simpa using h1
        refine (mem_Hext_iff G k).mpr ⟨_, h', τ, ?_⟩
        ext (z | j)
        · have hz := congrArg (fun e => (Equiv.sumCongr (shiftPerm G k g) (1 : Equiv.Perm (Fin r)))⁻¹
            (e (Equiv.sumCongr (shiftPerm G k g) (1 : Equiv.Perm (Fin r)) (Sum.inl z)))) hEq
          simpa [Equiv.Perm.mul_apply] using hz
        · have hj := congrArg (fun e => (Equiv.sumCongr (shiftPerm G k g) (1 : Equiv.Perm (Fin r)))⁻¹
            (e (Equiv.sumCongr (shiftPerm G k g) (1 : Equiv.Perm (Fin r)) (Sum.inr j)))) hEq
          simpa [Equiv.Perm.mul_apply] using hj
    refine ⟨⟨Equiv.sumCongr (shiftPerm G k g) 1, hmem⟩, ?_⟩
    have hres : restrictHom G k hr ⟨Equiv.sumCongr (shiftPerm G k g) 1, hmem⟩ =
        ⟨shiftPerm G k g, shiftPerm_mem_normalizer G k g⟩ := by
      apply Subtype.ext; ext z
      have h := restrictLeft_spec G k hr ⟨Equiv.sumCongr (shiftPerm G k g) 1, hmem⟩ z
      exact (Sum.inl.inj h).symm
    change phiH0 G k hk_ge hk_inj (restrictHom G k hr ⟨Equiv.sumCongr (shiftPerm G k g) 1, hmem⟩) = g
    rw [hres]
    exact phiH0_shiftPerm G k hk_ge hk_inj g
  have hker : Φ.ker = (Hext G k r).subgroupOf
      (Subgroup.normalizer (Hext G k r : Set (Equiv.Perm (Pt G k ⊕ Fin r)))) := by
    ext σ
    simp only [Φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_subgroupOf]
    have hker0 : phiH0 G k hk_ge hk_inj (restrictHom G k hr σ) = 1 ↔
        restrictLeft G k hr σ ∈ H0 G k := by
      have := congrArg (fun S => restrictHom G k hr σ ∈ S) (phiH0_ker G k hk_ge hk_inj)
      simpa [Subgroup.mem_subgroupOf, restrictHom] using this
    rw [hker0, mem_Hext_iff]
    constructor
    · intro hL
      have hR : ∀ j : Fin r, ∃ j', σ.1 (Sum.inr j) = Sum.inr j' :=
        norm_Hext_preserves_inr G k hr σ.2
      choose τfun hτ using hR
      have hτ_inj : Function.Injective τfun := fun j₁ j₂ heq => by
        have := σ.1.injective ((hτ j₁).trans (by rw [heq]; exact (hτ j₂).symm))
        simpa using this
      let τ : Equiv.Perm (Fin r) :=
        Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨restrictLeft G k hr σ, hL, τ, ?_⟩
      ext (z | j)
      · exact restrictLeft_spec G k hr σ z
      · exact hτ j
    · rintro ⟨h, hh, τ, hEq⟩
      have hres : restrictLeft G k hr σ = h := by
        ext z
        have hz := restrictLeft_spec G k hr σ z
        rw [hEq] at hz
        exact (Sum.inl.inj hz).symm
      rwa [hres]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Φ hsurj)⟩

end Core

end EntinTsang

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' f g := by ext x; simp [Equiv.permCongr_apply]

theorem OMA.solution : OMA.R_arxiv_2408_12441_R1.H1 := by
  intro G _ _
  have : Fintype G := Fintype.ofFinite G
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let k : G → ℕ := fun d => 5 + (eG d).val
  have hk_ge : ∀ d : G, 5 ≤ k d := fun d => by dsimp [k]; omega
  have hk_inj : Function.Injective k := fun d₁ d₂ h => by
    dsimp [k] at h
    exact eG.injective (Fin.ext (by omega))
  refine ⟨2 * Fintype.card (EntinTsang.Pt G k) + 1, fun n hn => ?_⟩
  let r := n - Fintype.card (EntinTsang.Pt G k)
  have hr : Fintype.card (EntinTsang.Pt G k) < r := by dsimp [r]; omega
  have hcard : Fintype.card (EntinTsang.Pt G k ⊕ Fin r) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    dsimp [r]
    omega
  let e : (EntinTsang.Pt G k ⊕ Fin r) ≃ Fin n := Fintype.equivOfCardEq hcard
  let ePerm : Equiv.Perm (Fin n) ≃* Equiv.Perm (EntinTsang.Pt G k ⊕ Fin r) :=
    permCongrMulEquiv e.symm
  let H : Subgroup (Equiv.Perm (Fin n)) := (EntinTsang.Hext G k r).comap ePerm.toMonoidHom
  obtain ⟨iso1⟩ :=
    OMA.R_arxiv_2408_12441_R1.normalizer_quotient_transport ePerm (EntinTsang.Hext G k r)
  obtain ⟨iso2⟩ := EntinTsang.exists_Hext_quotient_iso G k hk_ge hk_inj hr
  exact ⟨H, ⟨iso1.trans iso2⟩⟩
