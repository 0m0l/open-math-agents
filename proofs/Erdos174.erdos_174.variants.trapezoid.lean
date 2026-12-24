import FormalConjectures.ErdosProblems.«174»

namespace OMA.E174
open Erdos174

section Framework
variable {X : Type} (D : X → X → ℝ)

def Dil (d : ℝ) {ι : Type} [Fintype ι] (Φ : X → ι → X) : Prop :=
  ∀ x x', ∑ i, D (Φ x i) (Φ x' i) = d * D x x'

def Cls (E : X → X → Prop) {ι : Type} (Φ : X → ι → X) : Prop :=
  ∀ i, (∀ x x', Φ x i = Φ x' i) ∨ (∀ x, E (Φ x i) x)

def Hyp (E R : X → X → Prop) (d : ℝ) : Prop :=
  ∀ (κ : Type) [Finite κ], ∃ (ι : Type) (_ : Fintype ι), ∀ c : (ι → X) → κ,
    ∃ Φ : X → ι → X, Dil D d Φ ∧ Cls E Φ ∧ ∀ x x', R x x' → c (Φ x) = c (Φ x')

lemma dil_comp {J : Type} [Fintype J] {β : J → Type} [∀ j, Fintype (β j)] {d' d : ℝ}
    {Φ' : X → J → X} {Φ : ∀ j, X → β j → X} (h' : Dil D d' Φ') (h : ∀ j, Dil D d (Φ j)) :
    Dil D (d' * d) (fun x (p : Σ j, β j) => Φ p.1 (Φ' x p.1) p.2) := fun x x' => by
  rw [Fintype.sum_sigma]
  simp only [fun j => h j (Φ' x j) (Φ' x' j), ← Finset.mul_sum, h' x x']; ring

lemma cls_comp {J : Type} {β : J → Type} {E₁ E₂ E₃ : X → X → Prop} {Φ' : X → J → X} {Φ : ∀ j, X → β j → X}
    (h' : Cls E₁ Φ') (h : ∀ j, Cls E₂ (Φ j)) (hE : ∀ a b c, E₂ a b → E₁ b c → E₃ a c) :
    Cls E₃ (fun x (p : Σ j, β j) => Φ p.1 (Φ' x p.1) p.2) := fun ⟨j, b⟩ =>
  (h' j).elim (fun h1 => Or.inl fun x x' => by dsimp only; rw [h1 x x']) fun h1 =>
    (h j b).elim (fun h2 => Or.inl fun _ _ => h2 _ _) fun h2 => Or.inr fun x => hE _ _ _ (h2 _) (h1 x)

def optFam {α : Type} (ι₀ : Type) (β : α → Type) : Option α → Type | none => ι₀ | some a => β a
def optGlue {α ι₀ : Type} {β : α → Type} {Y : Type} (w : ι₀ → Y) (rest : ∀ a, β a → Y) : ∀ o, optFam ι₀ β o → Y
  | none => w | some a => rest a
def optWord {α ι₀ : Type} {β : α → Type} {Y : Type} (Φ₀ : Y → ι₀ → Y) (Φ : ∀ a, Y → β a → Y) : ∀ o, Y → optFam ι₀ β o → Y
  | none => Φ₀ | some a => Φ a
abbrev optFin {α ι₀ : Type} {β : α → Type} (h₀ : Fintype ι₀) (h : ∀ a, Fintype (β a)) : ∀ o, Fintype (optFam ι₀ β o)
  | none => h₀ | some a => h a

lemma prod_lemma [Finite X] {E R : X → X → Prop} {d : ℝ} (h : Hyp D E R d) (J : Type) [Finite J] :
    ∀ (κ : Type) [Finite κ], ∃ (β : J → Type) (_ : ∀ j, Fintype (β j)),
      ∀ c : (∀ j, β j → X) → κ, ∃ Φ : ∀ j, X → β j → X, (∀ j, Dil D d (Φ j)) ∧ (∀ j, Cls E (Φ j)) ∧
        ∀ x x' : J → X, (∀ j, R (x j) (x' j) ∨ x j = x' j) → c (fun j => Φ j (x j)) = c (fun j => Φ j (x' j)) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro κ _; obtain ⟨β, hβ, H⟩ := ih κ
    refine ⟨fun j => β (e.symm j), fun j => hβ _, fun c => ?_⟩
    obtain ⟨Φ, h1, h2, h3⟩ := H fun f => c fun j => f (e.symm j)
    exact ⟨fun j => Φ (e.symm j), fun _ => h1 _, fun _ => h2 _, fun x x' hx => by
      simpa using h3 (fun a => x (e a)) (fun a => x' (e a)) fun a => hx (e a)⟩
  | h_empty =>
    intro κ _
    exact ⟨fun _ => PEmpty, fun _ => inferInstance, fun c => ⟨fun j => j.elim, fun j => j.elim, fun j => j.elim,
      fun _ _ _ => congrArg c (funext fun j => j.elim)⟩⟩
  | @h_option α _ ih =>
    intro κ _; obtain ⟨β, hβ, H⟩ := ih (X → κ); obtain ⟨ι₀, hι₀, H₀⟩ := h ((∀ a, β a → X) → κ)
    refine ⟨optFam ι₀ β, optFin hι₀ hβ, fun c => ?_⟩
    obtain ⟨Φ₀, a1, a2, a3⟩ := H₀ fun w rest => c (optGlue w rest)
    obtain ⟨Φ, b1, b2, b3⟩ := H fun rest x₀ => c (optGlue (Φ₀ x₀) rest)
    refine ⟨optWord Φ₀ Φ, fun o => by cases o <;> [exact a1; exact b1 _], fun o => by cases o <;> [exact a2; exact b2 _], fun x x' hx => ?_⟩
    have e1 (z : Option α → X) : (fun o => optWord Φ₀ Φ o (z o)) = optGlue (Φ₀ (z none)) fun a => Φ a (z (some a)) :=
      funext fun o => by cases o <;> rfl
    rw [e1 x, e1 x']
    refine (congrFun (b3 (fun a => x (some a)) (fun a => x' (some a)) fun a => hx (some a)) (x none)).trans ?_
    rcases hx none with hR | heq
    · exact congrFun (a3 _ _ hR) _
    · rw [heq]

lemma hyp_step [Finite X] {E : X → X → Prop} {d : ℝ} (τ : X → X) (hD0 : ∀ x, D x x = 0) (hτ : ∀ x x', D (τ x) (τ x') = D x x')
    (hrefl : ∀ x, E x x) (htrans : ∀ a b c, E a b → E b c → E a c) (hb : ∀ x x', E x x' → E (τ x) (τ x'))
    (hc : ∀ x, E (τ (τ x)) x) (hQ : ∀ y, Hyp D E (fun x x' => E x y ∧ E x' y) d) (y : X) :
    Hyp D (fun a b => E a b ∨ E a (τ b)) (fun x x' => (E x y ∨ E x (τ y)) ∧ (E x' y ∨ E x' (τ y))) (2 * (d * d)) := by
  classical
  have h2 : Hyp D E (fun x x' => (E x y ∧ E x' y) ∨ (E x (τ y) ∧ E x' (τ y))) (d * d) := fun κ _ => by
    obtain ⟨ι₁, _, hι₁⟩ := hQ y κ; obtain ⟨β, _, hβ⟩ := prod_lemma D (hQ (τ y)) ι₁ κ
    refine ⟨Σ j, β j, inferInstance, fun c => ?_⟩
    obtain ⟨Φ, hΦd, hΦc, hΦ⟩ := hβ fun f => c fun p => f p.1 p.2
    obtain ⟨Φ', hd', hc', hΦ'⟩ := hι₁ fun x => c fun p => Φ p.1 (x p.1) p.2
    refine ⟨fun x p => Φ p.1 (Φ' x p.1) p.2, dil_comp D hd' hΦd, cls_comp hc' hΦc htrans, ?_⟩
    rintro x x' (h | h)
    · exact hΦ' x x' h
    · exact hΦ (Φ' x) (Φ' x') fun j => (hc' j).elim (fun h1 => Or.inr (h1 x x')) fun h1 => Or.inl ⟨htrans _ _ _ (h1 x) h.1, htrans _ _ _ (h1 x') h.2⟩
  intro κ _; have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨β, _, hβ⟩ := prod_lemma D h2 (Option κ) κ
  refine ⟨Σ j, β j, inferInstance, fun c => ?_⟩
  obtain ⟨Φ, hΦd, hΦc, hΦ⟩ := hβ fun f => c fun p => f p.1 p.2
  obtain ⟨j₁, j₂, hne, hu⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j₀ : Option κ => c fun p => Φ p.1 (if p.1 = j₀ then τ y else y) p.2) (by simp)
  let Φ' (x : X) (j : Option κ) : X := if j = j₁ then τ x else if j = j₂ then x else y
  have hd' : Dil D 2 Φ' := fun x x' => by
    have : ∀ j, D (Φ' x j) (Φ' x' j) = (if j = j₁ then D x x' else 0) + (if j = j₂ then D x x' else 0) := fun j => by
      rcases eq_or_ne j j₁ with rfl | h1
      · simp [Φ', hτ, hne]
      · rcases eq_or_ne j j₂ with rfl | h2'
        · simp [Φ', h1, hD0]
        · simp [Φ', h1, h2', hD0]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  have hc' : Cls (fun a b => a = b ∨ a = τ b) Φ' := fun j => by
    rcases eq_or_ne j j₁ with rfl | h1
    · exact Or.inr fun x => Or.inr (by simp [Φ'])
    · rcases eq_or_ne j j₂ with rfl | h2'
      · exact Or.inr fun x => Or.inl (by simp [Φ', h1])
      · exact Or.inl fun x x' => by simp [Φ', h1, h2']
  refine ⟨fun x p => Φ p.1 (Φ' x p.1) p.2, dil_comp D hd' hΦd,
    cls_comp hc' hΦc (by rintro a b c hab (rfl | rfl); exact Or.inl hab; exact Or.inr hab), ?_⟩
  have key (x : X) (hx : E x y ∨ E x (τ y)) : c (fun p => Φ p.1 (Φ' x p.1) p.2) = c (fun p => Φ p.1 (if p.1 = j₁ then τ y else y) p.2) := by
    rcases hx with hx | hx
    · refine hΦ (Φ' x) (fun j => if j = j₁ then τ y else y) fun j => ?_
      rcases eq_or_ne j j₁ with rfl | h1
      · exact Or.inl (Or.inr (by simp [Φ', hb _ _ hx, hrefl]))
      · rcases eq_or_ne j j₂ with rfl | h2'
        · exact Or.inl (Or.inl (by simp [Φ', h1, hx, hrefl]))
        · exact Or.inr (by simp [Φ', h1, h2'])
    · refine (hΦ (Φ' x) (fun j => if j = j₂ then τ y else y) fun j => ?_).trans hu.symm
      rcases eq_or_ne j j₁ with rfl | h1
      · exact Or.inl (Or.inl (by simp [Φ', hne, htrans _ _ _ (hb _ _ hx) (hc y), hrefl]))
      · rcases eq_or_ne j j₂ with rfl | h2'
        · exact Or.inl (Or.inr (by simp [Φ', h1, hx, hrefl]))
        · exact Or.inr (by simp [Φ', h1, h2'])
  rintro x x' ⟨hx, hx'⟩; exact (key x hx).trans (key x' hx').symm

def Ef (f : Equiv.Perm X) (x x' : X) : Prop := ∃ k : ℕ, x = (f ^ k) x'
def dd : ℕ → ℝ | 0 => 1 | a + 1 => 2 * (dd a * dd a)

lemma pow_two_case [Finite X] (hD0 : ∀ x, D x x = 0) : ∀ (a : ℕ) (f : Equiv.Perm X),
    (∀ x x', D (f x) (f x') = D x x') → f ^ (2 ^ a) = 1 → ∀ y, Hyp D (Ef f) (fun x x' => Ef f x y ∧ Ef f x' y) (dd a)
  | 0, f, _, h1, y => fun κ _ => by
    have hf1 : f = 1 := by simpa using h1
    subst hf1
    exact ⟨Unit, inferInstance, fun c => ⟨fun x _ => x, fun _ _ => by simp [dd], fun _ => Or.inr fun _ => ⟨0, by simp⟩, by rintro _ _ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩; simp⟩⟩
  | a + 1, f, hf, h1, y => by
    have hQ := pow_two_case hD0 a (f * f) (fun _ _ => by simp [hf]) (by rw [← pow_two, ← pow_mul, ← pow_succ']; exact h1)
    have h := hyp_step D f hD0 hf (fun _ => ⟨0, by simp⟩) (by rintro _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨k + l, by rw [pow_add, Equiv.Perm.mul_apply]⟩)
      (by rintro _ _ ⟨k, rfl⟩; exact ⟨k, by rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_two, ← pow_mul, ← pow_succ', ← pow_succ]⟩)
      (fun _ => ⟨1, by simp⟩) hQ y
    intro κ _; obtain ⟨ι, hι, H⟩ := h κ
    refine ⟨ι, hι, fun c => ?_⟩; obtain ⟨Φ, h1, h2, h3⟩ := H c
    refine ⟨Φ, h1, fun i => (h2 i).elim Or.inl fun hi => Or.inr fun x => (hi x).elim
      (fun ⟨k, hk⟩ => ⟨2 * k, by rw [pow_mul, pow_two]; exact hk⟩)
      (fun ⟨k, hk⟩ => ⟨2 * k + 1, by rw [pow_succ, pow_mul, pow_two, Equiv.Perm.mul_apply]; exact hk⟩), fun x x' ⟨hx, hx'⟩ => ?_⟩
    have aux {z} (hz : Ef f z y) : Ef (f * f) z y ∨ Ef (f * f) z (f y) := by
      obtain ⟨k, rfl⟩ := hz; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact Or.inl ⟨m, by rw [pow_mul, pow_two]⟩
      · exact Or.inr ⟨m, by rw [pow_succ, pow_mul, pow_two, Equiv.Perm.mul_apply]⟩
    exact h3 x x' ⟨aux hx, aux hx'⟩

end Framework

def D2 (p q : ℂ × ℝ) : ℝ := (p.1.re - q.1.re) ^ 2 + (p.1.im - q.1.im) ^ 2 + (p.2 - q.2) ^ 2

noncomputable def rot (ζ : ℂ) (hζ : ζ ≠ 0) : Equiv.Perm (ℂ × ℝ) :=
  ⟨fun p => (ζ * p.1, -p.2), fun p => (ζ⁻¹ * p.1, -p.2), fun p => by simp [hζ], fun p => by simp [hζ]⟩

def cj : Equiv.Perm (ℂ × ℝ) :=
  ⟨fun p => (starRingEnd ℂ p.1, p.2), fun p => (starRingEnd ℂ p.1, p.2), fun p => by simp, fun p => by simp⟩

def Orb (n : ℕ) (p₀ : ℂ × ℝ) : Set (ℂ × ℝ) :=
  {p | (p.1 ^ n = p₀.1 ^ n ∨ p.1 ^ n = (starRingEnd ℂ p₀.1) ^ n) ∧ (p.2 = p₀.2 ∨ p.2 = -p₀.2)}

lemma orb_rot (n : ℕ) (p₀ : ℂ × ℝ) (ζ : ℂ) (hζ : ζ ≠ 0) (hn : ζ ^ n = 1) (p : ℂ × ℝ) :
    rot ζ hζ p ∈ Orb n p₀ ↔ p ∈ Orb n p₀ := by
  have e : (-p.2 = p₀.2 ∨ -p.2 = -p₀.2) ↔ (p.2 = p₀.2 ∨ p.2 = -p₀.2) := by
    constructor <;> (rintro (h | h); exact Or.inr (by linarith); exact Or.inl (by linarith))
  simp only [Orb, Set.mem_ofPred_eq, rot, Equiv.coe_fn_mk, mul_pow, hn, one_mul, e]

lemma orb_cj (n : ℕ) (p₀ : ℂ × ℝ) (p : ℂ × ℝ) : cj p ∈ Orb n p₀ ↔ p ∈ Orb n p₀ := by
  have key (u v : ℂ) : (starRingEnd ℂ u) ^ n = v ↔ u ^ n = starRingEnd ℂ v :=
    ⟨fun h => by simpa using congrArg (starRingEnd ℂ) h, fun h => by simpa using congrArg (starRingEnd ℂ) h⟩
  simp only [Orb, Set.mem_ofPred_eq, cj, Equiv.coe_fn_mk, key, map_pow, Complex.conj_conj]; rw [or_comm]

lemma core (a : ℕ) (ha : 1 ≤ a) (ζ : ℂ) (hζ : ζ ≠ 0) (hζ1 : ζ.re ^ 2 + ζ.im ^ 2 = 1) (hζa : ζ ^ (2 ^ a) = 1)
    (p₀ : ℂ × ℝ) (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι), ∀ c : (ι → ℂ × ℝ) → κ, ∃ Ψ : ℂ × ℝ → ι → ℂ × ℝ,
      (∀ p q, p ∈ Orb (2 ^ a) p₀ → q ∈ Orb (2 ^ a) p₀ → ∑ i, D2 (Ψ p i) (Ψ q i) = 2 * (dd a * dd a) * D2 p q) ∧
      c (Ψ (cj p₀)) = c (Ψ p₀) ∧ c (Ψ (rot ζ hζ p₀)) = c (Ψ p₀) ∧ c (Ψ (cj (rot ζ hζ p₀))) = c (Ψ p₀) := by
  classical
  have hfin : Finite (Orb (2 ^ a) p₀) := by
    have h1 (c : ℂ) : {x : ℂ | x ^ (2 ^ a) = c}.Finite :=
      (Multiset.finite_toSet (Polynomial.nthRoots (2 ^ a) c)).subset fun _ hx => (Polynomial.mem_nthRoots (by positivity)).2 hx
    exact ((((h1 _).union (h1 _)).prod (Set.toFinite {p₀.2, -p₀.2})).subset fun ⟨_, _⟩ h => h).to_subtype
  let ρ : Equiv.Perm (Orb (2 ^ a) p₀) := (rot ζ hζ).subtypePerm (orb_rot (2 ^ a) p₀ ζ hζ hζa)
  let σ : Equiv.Perm (Orb (2 ^ a) p₀) := cj.subtypePerm (orb_cj (2 ^ a) p₀)
  let D (x x' : Orb (2 ^ a) p₀) : ℝ := D2 x.1 x'.1
  have hpow (k : ℕ) (p : ℂ × ℝ) : (rot ζ hζ ^ k) p = (ζ ^ k * p.1, (-1) ^ k * p.2) := by
    induction k generalizing p with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih]; exact Prod.ext (by simp [rot, pow_succ]; ring) (by simp [rot, pow_succ])
  have hρval (k : ℕ) (x : Orb (2 ^ a) p₀) : ((ρ ^ k) x).1 = (rot ζ hζ ^ k) x.1 := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih (ρ x), pow_succ, Equiv.Perm.mul_apply]; rfl
  have heven : ((-1 : ℝ)) ^ (2 ^ a) = 1 := Even.neg_one_pow (Nat.even_pow.2 ⟨even_two, by omega⟩)
  let m := 2 ^ a - 1; have hm : m + 1 = 2 ^ a := Nat.sub_add_cancel Nat.one_le_two_pow
  have hodd : ((-1 : ℝ)) ^ m = -1 := by linarith [show ((-1 : ℝ)) ^ m * (-1) = 1 by rw [← pow_succ, hm, heven]]
  have hconj : starRingEnd ℂ ζ = ζ ^ m := mul_right_cancel₀ hζ <|
    (Complex.ext (by simp [Complex.mul_re]; linarith) (by simp [Complex.mul_im]; ring) : starRingEnd ℂ ζ * ζ = 1).trans
      (by rw [← pow_succ, hm, hζa] : ζ ^ m * ζ = 1).symm
  have hρa : ρ ^ (2 ^ a) = 1 := Equiv.ext fun x => Subtype.ext (by rw [hρval, hpow, hζa, heven]; simp)
  have hσσ (x : Orb (2 ^ a) p₀) : σ (σ x) = x := Subtype.ext (by change cj (cj x.1) = x.1; simp [cj])
  have hσρ (x : Orb (2 ^ a) p₀) : σ (ρ x) = (ρ ^ m) (σ x) := Subtype.ext <| by
    rw [hρval]; change cj (rot ζ hζ x.1) = (rot ζ hζ ^ m) (cj x.1); rw [hpow, hodd, ← hconj]; simp [cj, rot]
  have aux (k : ℕ) (x : Orb (2 ^ a) p₀) : σ ((ρ ^ k) x) = (ρ ^ (m * k)) (σ x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih (ρ x), hσρ, ← Equiv.Perm.mul_apply, ← pow_add, Nat.mul_succ]
  have h := hyp_step D σ (fun x => by simp [D, D2]) (fun x x' => by simp [D, D2, σ, cj]; ring)
    (fun _ => ⟨0, by simp⟩) (by rintro _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩; exact ⟨k + l, by rw [pow_add, Equiv.Perm.mul_apply]⟩)
    (by rintro _ _ ⟨k, rfl⟩; exact ⟨m * k, aux k _⟩) (fun x => by rw [hσσ]; exact ⟨0, by simp⟩)
    (pow_two_case D (fun x => by simp [D, D2]) a ρ (fun x x' => by
      simp [D, D2, ρ, rot]
      linear_combination ((x.1.1.re - x'.1.1.re) ^ 2 + (x.1.1.im - x'.1.1.im) ^ 2) * hζ1) hρa) ⟨p₀, Or.inl rfl, Or.inl rfl⟩
  obtain ⟨ι, hι, H⟩ := h κ; refine ⟨ι, hι, fun c => ?_⟩
  obtain ⟨Φ, h1, _, h3⟩ := H fun f => c fun i => (f i).1
  let Ψ (p : ℂ × ℝ) : ι → ℂ × ℝ := if hp : p ∈ Orb (2 ^ a) p₀ then fun i => (Φ ⟨p, hp⟩ i).1 else fun _ => p
  have m0 : p₀ ∈ Orb (2 ^ a) p₀ := ⟨Or.inl rfl, Or.inl rfl⟩
  have m1 := (orb_cj (2 ^ a) p₀ p₀).2 m0; have m2 := (orb_rot (2 ^ a) p₀ ζ hζ hζa p₀).2 m0; have m3 := (orb_cj (2 ^ a) p₀ _).2 m2
  have b0 : Ef ρ ⟨p₀, m0⟩ ⟨p₀, m0⟩ ∨ Ef ρ ⟨p₀, m0⟩ (σ ⟨p₀, m0⟩) := Or.inl ⟨0, by simp⟩
  exact ⟨Ψ, fun p q hp hq => by simp only [Ψ, dif_pos hp, dif_pos hq]; exact h1 ⟨p, hp⟩ ⟨q, hq⟩,
    by simp only [Ψ, dif_pos m1, dif_pos m0]; exact h3 _ _ ⟨Or.inr ⟨0, Subtype.ext (by simp [σ])⟩, b0⟩,
    by simp only [Ψ, dif_pos m2, dif_pos m0]; exact h3 _ _ ⟨Or.inl ⟨1, Subtype.ext (by simp [ρ])⟩, b0⟩,
    by simp only [Ψ, dif_pos m3, dif_pos m0]; exact h3 _ _ ⟨Or.inr ⟨m, hσρ ⟨p₀, m0⟩⟩, b0⟩⟩

end OMA.E174

open OMA.E174 Erdos174

theorem OMA.solution : type_of% @Erdos174.erdos_174.variants.trapezoid := fun s t h hh => by
  refine ⟨Set.toFinite _, fun k _ => ?_⟩
  have hpos : 0 < |h| := abs_pos.2 hh; let L := |s + t| + 1; have hLpos : 0 < L := by dsimp [L]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (5 * L / |h|); let a := m + 2
  have h2a : 5 * L / |h| < (2 : ℝ) ^ a :=
    hm.trans ((by exact_mod_cast Nat.lt_two_pow_self : (m : ℝ) < (2 : ℝ) ^ m).trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h4 : (4 : ℝ) ≤ 2 ^ a := (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  let δ := 2 * Real.pi / 2 ^ a; have hδ' : δ * 2 ^ a = 2 * Real.pi := by dsimp [δ]; field_simp
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hsinpos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos (by nlinarith [Real.pi_pos])
  let ζ := Complex.exp (δ * Complex.I)
  have hζa : ζ ^ (2 ^ a) = 1 := by
    rw [← Complex.exp_nat_mul, show ((2 ^ a : ℕ) : ℂ) * ((δ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by
      have : ((δ * 2 ^ a : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by rw [hδ']
      push_cast at this ⊢; linear_combination Complex.I * this, Complex.exp_two_pi_mul_I]
  have hζ1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact Real.cos_sq_add_sin_sq δ
  have him : 0 < ζ.im := by rw [Complex.exp_ofReal_mul_I_im]; exact hsinpos
  have hg : ((s + t) * (1 - ζ.re) / ζ.im) ^ 2 ≤ h ^ 2 := by
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hsin := Real.mul_le_sin hδpos.le (by nlinarith [Real.pi_pos] : δ ≤ Real.pi / 2)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := δ); have hcos1 := Real.cos_le_one δ
    have h5 : 5 * L < |h| * 2 ^ a := by rw [div_lt_iff₀ hpos] at h2a; linarith
    have e3 : L * δ * Real.pi ≤ 4 * |h| := le_of_mul_le_mul_right (by
      have hpp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have e4 : L * δ * Real.pi * 2 ^ a = 2 * L * Real.pi ^ 2 := by linear_combination L * Real.pi * hδ'
      nlinarith : L * δ * Real.pi * 2 ^ a ≤ 4 * |h| * 2 ^ a) (by positivity)
    have key : |s + t| * (1 - Real.cos δ) ≤ |h| * Real.sin δ := calc
      |s + t| * (1 - Real.cos δ) ≤ L * (δ ^ 2 / 2) := mul_le_mul (by dsimp [L]; linarith) (by linarith) (by linarith) hLpos.le
      _ ≤ |h| * (2 / Real.pi * δ) := by
        rw [show |h| * (2 / Real.pi * δ) = (4 * |h|) * (δ / (2 * Real.pi)) by field_simp; ring,
          show L * (δ ^ 2 / 2) = (L * δ * Real.pi) * (δ / (2 * Real.pi)) by field_simp]
        exact mul_le_mul_of_nonneg_right e3 (by positivity)
      _ ≤ |h| * Real.sin δ := mul_le_mul_of_nonneg_left hsin hpos.le
    rw [← sq_abs, ← sq_abs h]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rwa [abs_div, abs_mul, abs_of_pos hsinpos, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos δ), div_le_iff₀ hsinpos]
  let g := (s + t) * (1 - ζ.re) / ζ.im; let xA := (t - s * ζ.re) / ζ.im; let w := Real.sqrt (h ^ 2 - g ^ 2) / 2
  have hw2 : g ^ 2 + 4 * w ^ 2 = h ^ 2 := by
    have hg' : g ^ 2 ≤ h ^ 2 := hg
    rw [show w ^ 2 = (h ^ 2 - g ^ 2) / 4 by dsimp only [w]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num]; ring
  have hg1 : g * ζ.im = (s + t) * (1 - ζ.re) := by dsimp [g]; field_simp [him.ne']
  have hx1 : xA * ζ.im = t - s * ζ.re := by dsimp [xA]; field_simp [him.ne']
  let p₀ : ℂ × ℝ := ((⟨xA, s⟩ : ℂ), w)
  obtain ⟨ι, hι, H⟩ := core a (by omega) ζ (Complex.exp_ne_zero _) hζ1 hζa p₀ (Fin k)
  have hdd : ∀ n, 0 < dd n := fun n => by induction n with | zero => simp [dd] | succ _ ih => simp only [dd]; positivity
  have hdpos : 0 < 2 * (dd a * dd a) := by have := hdd a; positivity
  refine ⟨Fintype.card (ι × Fin 3), fun c => ?_⟩
  let lam := (Real.sqrt (2 * (dd a * dd a)))⁻¹
  have hlam2 : lam ^ 2 * (2 * (dd a * dd a)) = 1 := by dsimp [lam]; rw [inv_pow, Real.sq_sqrt hdpos.le, inv_mul_cancel₀ hdpos.ne']
  let Pt (f : ι → ℂ × ℝ) : EuclideanSpace ℝ (Fin (Fintype.card (ι × Fin 3))) :=
    WithLp.toLp 2 fun j => lam * (![(f ((Fintype.equivFin (ι × Fin 3)).symm j).1).1.re,
      (f ((Fintype.equivFin (ι × Fin 3)).symm j).1).1.im, (f ((Fintype.equivFin (ι × Fin 3)).symm j).1).2] : Fin 3 → ℝ)
        ((Fintype.equivFin (ι × Fin 3)).symm j).2
  have hPt (f f' : ι → ℂ × ℝ) : dist (Pt f) (Pt f') ^ 2 = lam ^ 2 * ∑ i, D2 (f i) (f' i) := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have e := Equiv.sum_comp (Fintype.equivFin (ι × Fin 3)).symm fun q : ι × Fin 3 =>
      (lam * (![(f q.1).1.re, (f q.1).1.im, (f q.1).2] : Fin 3 → ℝ) q.2 -
        lam * (![(f' q.1).1.re, (f' q.1).1.im, (f' q.1).2] : Fin 3 → ℝ) q.2) ^ 2
    simp only [Pt, Real.dist_eq, sq_abs]; rw [e, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_three]; simp [D2]; ring
  obtain ⟨Ψ, hΨ, c1, c2, c3⟩ := H fun f => c (Pt f)
  have m0 : p₀ ∈ Orb (2 ^ a) p₀ := ⟨Or.inl rfl, Or.inl rfl⟩
  have m1 := (orb_cj (2 ^ a) p₀ p₀).2 m0; have m2 := (orb_rot (2 ^ a) p₀ ζ (Complex.exp_ne_zero _) hζa p₀).2 m0
  have m3 := (orb_cj (2 ^ a) p₀ _).2 m2
  let emb (v : EuclideanSpace ℝ (Fin 2)) : ℂ × ℝ := ((⟨xA - g * (v 1 / h), v 0⟩ : ℂ), w - 2 * w * (v 1 / h))
  have eA : emb !₂[s, 0] = p₀ := by simp [emb, p₀]
  have eB : emb !₂[-s, 0] = cj p₀ := by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [emb, p₀, cj]
  have eC : emb !₂[t, h] = rot ζ (Complex.exp_ne_zero _) p₀ := by
    have hre : ζ.re * xA - ζ.im * s = xA - g := by
      have e := (mul_eq_zero.1 (by linear_combination (ζ.re - 1) * hx1 + hg1 - s * hζ1 : (ζ.re * xA - ζ.im * s - (xA - g)) * ζ.im = 0)).resolve_right him.ne'
      linarith
    have him' : ζ.re * s + ζ.im * xA = t := by linear_combination hx1
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp only [emb, p₀, rot, Equiv.coe_fn_mk, Complex.mul_re]; simp [hh]; linarith
    · simp only [emb, p₀, rot, Equiv.coe_fn_mk, Complex.mul_im]; simp; linarith
    · simp [emb, p₀, rot, hh]; ring
  have eD : emb !₂[-t, h] = cj (rot ζ (Complex.exp_ne_zero _) p₀) := by
    rw [← eC]; refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [emb, cj]
  have hmem : ∀ v ∈ ({!₂[-s, 0], !₂[s, 0], !₂[-t, h], !₂[t, h]} : Set (EuclideanSpace ℝ (Fin 2))),
      emb v ∈ Orb (2 ^ a) p₀ ∧ c (Pt (Ψ (emb v))) = c (Pt (Ψ p₀)) := by
    rintro v (rfl | rfl | rfl | rfl)
    · rw [eB]; exact ⟨m1, c1⟩
    · rw [eA]; exact ⟨m0, rfl⟩
    · rw [eD]; exact ⟨m3, c3⟩
    · rw [eC]; exact ⟨m2, c2⟩
  have hD (v v' : EuclideanSpace ℝ (Fin 2)) : D2 (emb v) (emb v') = dist v v' ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
    simp only [emb, D2, Real.dist_eq, sq_abs]
    rw [show (v 1 - v' 1) ^ 2 = h ^ 2 * (v 1 / h - v' 1 / h) ^ 2 by field_simp, ← hw2]; ring
  refine ⟨fun v => Pt (Ψ (emb v.1)), (congruent_iff_dist_eq ..).2 fun v v' => ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_).symm,
    c (Pt (Ψ p₀)), fun v => (hmem v.1 v.2).2⟩
  rw [hPt, hΨ _ _ (hmem v.1 v.2).1 (hmem v'.1 v'.2).1, hD, ← mul_assoc, hlam2, one_mul]
