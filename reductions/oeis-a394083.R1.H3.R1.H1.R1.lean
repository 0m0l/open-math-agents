import OMAReductions.R_oeis_a394083_R1_H3_R1

-- Reduction oeis-a394083.R1.H3.R1.H1.R1 of step oeis-a394083.R1.H3.R1.H1
-- Credit: @doncan-orozco
-- Residues 2, 10 and 11 are proved: index-1 and index-2 current graphs with two apexes give
-- triangular embeddings of K_n minus a Hamiltonian path (the path-complement definitions are
-- those of statements/oeis-a393289.lean, credit @max-otc); deleting the edge that joins the two
-- ends of the path merges two triangles into one quadrilateral, which is the face count of the
-- step. Residue 7 is left, split by n modulo 24: H1 is n % 24 = 7 and H2 is n % 24 = 19.

/-!
# Genus of the n-path complement graph (OEIS A393289)

Source: https://oeis.org/A393289
Credit: @max-otc

Conjecture: a(n) = ceiling((n^2 - 9n + 14)/12) for all n ≥ 8, except a(10) = 3.
Conventions: vertices Fin n; i ~ j iff i ≠ j and |i - j| ≠ 1 (complement of the path P_n).
The genus is the minimum g over orientable rotation systems (a cyclic order on the neighbours
of each vertex) with V - E + F = 2 - 2g, where F is the number of face orbits of the
dart map (u,v) ↦ (v, σ_v u). For n ≥ 8 the graph is connected with all degrees ≥ 2.
-/

namespace OMA.PathCompl

/-- Adjacency in the complement of the path on Fin n. -/
private def adj (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val

open Classical in
/-- A rotation system: at each vertex a cyclic permutation whose support is exactly the neighbours. -/
private def IsRot (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (σ v).IsCycle ∧ (σ v).support = Finset.univ.filter (fun u => adj n v u)

/-- Darts (ordered adjacent pairs). -/
private abbrev Dart (n : ℕ) := {p : Fin n × Fin n // adj n p.1 p.2}

/-- Number of faces: orbits of the face-tracing map (u,v) ↦ (v, σ_v u) on darts. -/
private noncomputable def faces (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)))

/-- Genus: least g such that some rotation system has 2V - D + 2F = 4 - 4g (D = number of darts). -/
private noncomputable def genus (n : ℕ) : ℕ :=
  sInf {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
    2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)}

end OMA.PathCompl

namespace OMA.PathCompl.C2
open Equiv OMA.PathCompl

/-- `σ` is a rotation system of the graph `G` all of whose faces are triangles. -/
private structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
  cyc : ∀ v, (σ v).IsCycle
  supp : ∀ v u, σ v u ≠ u ↔ G v u
  tri : ∀ u v, G u v → σ (σ v u) v = u

/-- Replace the edge `xy` by `uw`, where `u = σ y x`, `w = σ x y` are the third vertices of its faces. -/
private def flipG {V : Type} (G : V → V → Prop) (x y u w : V) : V → V → Prop := fun a b =>
  (G a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)) ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)

private def flipR {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w : V) : V → Perm V := fun v =>
  if v = x then swap y w * σ x
  else if v = y then swap x u * σ y
  else if v = u then swap w x * σ u
  else if v = w then swap u y * σ w
  else σ v

/-- Vertices: `Z_m` and two apexes `A = inr false`, `B = inr true`. -/
private abbrev W (m : ℕ) := ZMod m ⊕ Bool

/-- The label `k` in `Z_m`, as a vertex. -/
private def pt (m k : ℕ) : W m := .inl ((k : ℕ) : ZMod m)

/-- The labels permuted by `phi`: `Z_m` without `0, 1, -1, -d1, -d2`. -/
private def inT (m d1 d2 x : ℕ) : Prop := 2 ≤ x ∧ x + 2 ≤ m ∧ x + d1 ≠ m ∧ x + d2 ≠ m

/-- A current assignment: `phi` permutes the labels in zero-sum triples modulo `m`. -/
private structure Good (m d1 d2 : ℕ) (phi : ℕ → ℕ) : Prop where
  b1 : 2 ≤ d1 ∧ d1 + 2 ≤ m
  b2 : 2 ≤ d2 ∧ d2 + 2 ≤ m
  ne : d1 ≠ d2
  ns : d1 + d2 ≠ m
  c1 : Nat.Coprime d1 m
  c2 : Nat.Coprime d2 m
  facts : ∀ x, inT m d1 d2 x → inT m d1 d2 (phi x) ∧ phi (phi (phi x)) = x ∧
    (x + phi x + phi (phi x)) % m = 0

/-- Local rotation: `d1 → A → -d1`, `d2 → B → -d2`, otherwise `x → phi (-x)`; `0, 1, -1` are fixed. -/
private def rhoF (m d1 d2 : ℕ) (phi : ℕ → ℕ) : W m → W m
  | .inr false => pt m (m - d1)
  | .inr true => pt m (m - d2)
  | .inl x => if x.val = d1 then .inr false else if x.val = d2 then .inr true
      else if x.val = 0 ∨ x.val = 1 ∨ x.val + 1 = m then .inl x
      else pt m (phi (m - x.val))

/-- `K_{m+2}` minus the cycle with steps `±1` and minus the edge `AB`. -/
private def G0 (m : ℕ) : W m → W m → Prop
  | .inl a, .inl b => b - a ≠ 0 ∧ b - a ≠ 1 ∧ b - a ≠ -1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

private def tr (m : ℕ) (a : ZMod m) : Perm (W m) := (Equiv.addLeft a).sumCongr (Equiv.refl Bool)

/-- The base rotation system: translates of `rho` at `Z_m`, the shifts by `d1` and `d2` at the apexes. -/
private def sig0 (m d1 d2 : ℕ) (rho : Perm (W m)) : W m → Perm (W m)
  | .inl a => tr m a * rho * (tr m a)⁻¹
  | .inr false => tr m (d1 : ZMod m)
  | .inr true => tr m (d2 : ZMod m)

/-- Equality modulo `m` of a sum of two residues. -/
private def Ad (m a b c : ℕ) : Prop := a + b = c ∨ a + b = c + m

/-- The four pinned triples and the points of the four flips. -/
private structure Pins (m d1 d2 : ℕ) (phi : ℕ → ℕ) (e f x x' q q' r r' P Q : ℕ) : Prop where
  he : Ad m d1 d1 e
  hf : Ad m d2 d2 f
  Te : inT m d1 d2 e ∧ inT m d1 d2 (m - e)
  Tf : inT m d1 d2 f ∧ inT m d1 d2 (m - f)
  h1 : phi (m - e) = x
  h2 : Ad m (phi e) e x'
  h3 : Ad m q f q'
  h4 : Ad m q (phi (m - f)) r
  h5 : Ad m q' (phi f) r'
  h6 : Ad m q d2 (P + 1)
  hP : (x = P ∧ x' = P + 1) ∨ (x = P + 1 ∧ x' = P)
  hQ : (r = Q ∧ r' = Q + 1) ∨ (r = Q + 1 ∧ r' = Q)
  hd : d1 = Q + 1
  lt : P + 1 < m ∧ q < m ∧ q' < m
  dis : P ≠ 0 ∧ P ≠ e ∧ P + 1 ≠ e ∧ Q ≠ 0 ∧ Q ≠ e ∧ Q + 1 ≠ e ∧ P ≠ Q ∧ P + 1 ≠ Q ∧ P ≠ Q + 1 ∧
    q ≠ 0 ∧ q ≠ e ∧ q ≠ P ∧ q ≠ P + 1 ∧ q ≠ Q ∧ q ≠ Q + 1 ∧
    q' ≠ 0 ∧ q' ≠ e ∧ q' ≠ P ∧ q' ≠ P + 1 ∧ q' ≠ Q ∧ q' ≠ Q + 1

/-- `G` is `K_{m+2}` minus the Hamiltonian path `Q, Q-1, …, P+1, B, A, Q+1, Q+2, …, P` (cyclically in `Z_m`). -/
private structure PathCompl (m P Q : ℕ) (G : W m → W m → Prop) : Prop where
  pp : ∀ a b, a < m → b < m → (G (pt m a) (pt m b) ↔ a ≠ b ∧
    (¬ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = m ∧ b = 0) ∨ (b + 1 = m ∧ a = 0)) ∨
      (a = P ∧ b = P + 1) ∨ (a = P + 1 ∧ b = P) ∨ (a = Q ∧ b = Q + 1) ∨ (a = Q + 1 ∧ b = Q)))
  pA : ∀ a, a < m → ((G (.inr false) (pt m a) ↔ a ≠ Q + 1) ∧ (G (pt m a) (.inr false) ↔ a ≠ Q + 1))
  pB : ∀ a, a < m → ((G (.inr true) (pt m a) ↔ a ≠ P + 1) ∧ (G (pt m a) (.inr true) ↔ a ≠ P + 1))
  pAB : ∀ x y : Bool, ¬ G (.inr x) (.inr y)

theorem l1_symm {n : ℕ} {a b : Fin n} (h : adj n a b) : adj n b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem l1_card (n : ℕ) (hn : 1 ≤ n) : Nat.card (Dart n) + 3 * n = n * n + 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let B : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let C : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hA : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]; simp
  have hB : B.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hC : C.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hmA : ∀ p, p ∈ A ↔ p.1.val = p.2.val := by
    rintro ⟨a, b⟩
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; rfl
    · intro h; exact ⟨a, rfl, Fin.ext h⟩
  have hmB : ∀ p, p ∈ B ↔ p.1.val + 1 = p.2.val := by
    rintro ⟨a, b⟩
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have hb := b.isLt
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext h⟩
  have hmC : ∀ p, p ∈ C ↔ p.2.val + 1 = p.1.val := by
    rintro ⟨a, b⟩
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have ha := a.isLt
      exact ⟨⟨b.val, by omega⟩, Fin.ext h, Fin.ext rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hmA] at h1; rw [hmB] at h2; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_union, hmA, hmB] at h1; rw [hmC] at h2; omega
  have hnot : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) = A ∪ B ∪ C := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, hmA, hmB, hmC]
    simp only [Finset.mem_univ, true_and, adj, ne_eq, Fin.ext_iff]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hnot, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hD : Nat.card (Dart (m+1)) = (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD]
  omega

theorem l1_faces (n : ℕ) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) :
    3 * faces n σ ≤ Nat.card (Dart n) ∧
      ((∀ u v, adj n u v → σ (σ v u) v = u) → 3 * faces n σ = Nat.card (Dart n)) := by
  classical
  have hmem : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    rw [← Equiv.Perm.mem_support, (h v).2]; simp
  have hstep : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    have h1 : σ p.1.2 p.1.1 ≠ p.1.1 := (hmem _ _).2 (l1_symm p.2)
    exact (hmem _ _).1 (fun e => h1 ((σ p.1.2).injective e))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), hstep p⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, f p = f0 p := fun p => rfl
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  have hF : faces n σ = Nat.card (Quot r) := rfl
  have hpow : ∀ (k : ℕ) (x : Dart n), Quot.mk r ((f ^ k) x) = Quot.mk r x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact (Quot.sound (r := r) (a := x) (b := f x) rfl).symm
  have hsame : ∀ x y : Dart n, Quot.mk r x = Quot.mk r y → f.SameCycle x y := by
    intro x y e
    let L : Quot r → Quotient (Equiv.Perm.SameCycle.setoid f) :=
      Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid f)) (by
        intro a b hab
        apply Quotient.sound
        have : b = f a := Subtype.ext hab
        show f.SameCycle a b
        rw [this]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    exact Quotient.exact (congrArg L e)
  have h1 : ∀ x : Dart n, f x ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : x.1.2 = x.1.1 := e'.1
    exact x.2.1 h2.symm
  have h2 : ∀ x : Dart n, f (f x) ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h3 : σ x.1.2 x.1.1 = x.1.1 := e'.1
    exact (hmem _ _).2 (l1_symm x.2) h3
  let g : Quot r × Fin 3 → Dart n := fun c => (f ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (f ^ i.val) c.out = (f ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quot.mk r) e
      rwa [hpow, hpow, Quot.out_eq, Quot.out_eq] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (f.injective e)
             | exact h1 x (f.injective e).symm)
    rw [hij]
  have hcard : Nat.card (Quot r × Fin 3) = 3 * faces n σ := by
    rw [Nat.card_prod, Nat.card_fin, hF, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hcard]
    exact Nat.card_le_card_of_injective g ginj
  · intro tri
    have h3 : f ^ 3 = 1 := by
      ext1 x
      have t1 := tri _ _ x.2
      have t2 := tri _ _ (hstep x)
      rw [t1] at t2
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      apply Subtype.ext
      show (σ (σ x.1.2 x.1.1) x.1.2, σ (σ (σ x.1.2 x.1.1) x.1.2) (σ x.1.2 x.1.1)) = x.1
      rw [t1]
      exact Prod.ext rfl t2
    have gsurj : Function.Surjective g := by
      intro p
      obtain ⟨k, hk⟩ := (hsame (Quot.mk r p).out p (Quot.out_eq _)).exists_nat_pow_eq
      refine ⟨(Quot.mk r p, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
      show (f ^ (k % 3)) (Quot.mk r p).out = p
      rw [← pow_eq_pow_mod k h3]
      exact hk
    rw [← hcard]
    exact Nat.card_eq_of_bijective g ⟨ginj, gsurj⟩

theorem genus_of_triRot (n g : ℕ) (σ : Fin n → Perm (Fin n)) (h : TriRot (adj n) σ)
    (hn : 8 ≤ n) (hg : n*n + 14 = 9*n + 12*g) : genus n = g := by
  have hrot : IsRot n σ := by
    intro v
    refine ⟨h.cyc v, ?_⟩
    ext u
    rw [Equiv.Perm.mem_support, h.supp]
    simp
  have hD := l1_card n (by omega)
  have hD' : (Nat.card (Dart n) : ℤ) + 3 * (n:ℤ) = (n:ℤ) * n + 2 := by exact_mod_cast hD
  have hg' : (n:ℤ) * n + 14 = 9 * n + 12 * g := by exact_mod_cast hg
  have hmemg : g ∈ {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
      2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)} := by
    refine ⟨σ, hrot, ?_⟩
    have hF := (l1_faces n σ hrot).2 h.tri
    have hF' : 3 * (faces n σ : ℤ) = (Nat.card (Dart n) : ℤ) := by exact_mod_cast hF
    omega
  refine le_antisymm (Nat.sInf_le hmemg) (le_csInf ⟨g, hmemg⟩ ?_)
  rintro g' ⟨τ, hτ, e⟩
  have hF := (l1_faces n τ hτ).1
  have hF' : 3 * (faces n τ : ℤ) ≤ (Nat.card (Dart n) : ℤ) := by exact_mod_cast hF
  omega

lemma l2_del {V : Type} [DecidableEq V] (f : Perm V) {m p q : V} (h1 : f m = p) (h2 : f p = q)
    (hmp : m ≠ p) :
    (swap p q * f) m = q ∧ (swap p q * f) p = p ∧ ∀ a, a ≠ m → a ≠ p → (swap p q * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_left]
  · rw [Perm.mul_apply, h2, swap_apply_right]
  · intro a ham hap
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact ham (f.injective (e.trans h1.symm))
    · intro e; exact hap (f.injective (e.trans h2.symm))

lemma l2_ins {V : Type} [DecidableEq V] (f : Perm V) {y x w : V} (h1 : f y = x) (h2 : f w = w)
    (hyx : y ≠ x) (hwx : w ≠ x) :
    (swap w x * f) y = w ∧ (swap w x * f) w = x ∧ ∀ a, a ≠ y → a ≠ w → (swap w x * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_right]
  · rw [Perm.mul_apply, h2, swap_apply_left]
  · intro a hay haw
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact haw (f.injective (e.trans h2.symm))
    · intro e; exact hay (f.injective (e.trans h1.symm))

lemma l2_cyc {V : Type} [DecidableEq V] (f : Perm V) (hf : f.IsCycle) {y x w : V} (h1 : f y = x)
    (h2 : f w = w) (hyx : y ≠ x) (hwx : w ≠ x) : (swap w x * f).IsCycle := by
  obtain ⟨gy, gw, go⟩ := l2_ins f h1 h2 hyx hwx
  set g := swap w x * f with hg
  have hfx : f x ≠ x := fun e => hyx (f.injective (h1.trans e.symm))
  have hyw : y ≠ w := fun e => hwx (by rw [← h2, ← e, h1])
  have hxy : Perm.SameCycle g x y := by
    have : Perm.SameCycle g y (g (g y)) :=
      Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g y))
    rw [gy, gw] at this
    exact this.symm
  have step : ∀ b, b ≠ w → (Perm.SameCycle g x b ↔ Perm.SameCycle g x (f b)) := by
    intro b hb
    by_cases e : b = y
    · subst e
      rw [h1]
      exact ⟨fun _ => Perm.SameCycle.refl g x, fun _ => hxy⟩
    · rw [← go b e hb]
      exact Perm.sameCycle_apply_right.symm
  have mov : ∀ i : ℤ, (f ^ i) x ≠ w := by
    intro i e
    have h3 : (f ^ i) (f x) = (f ^ i) x := by
      have : f ((f ^ i) x) = (f ^ i) x := by rw [e, h2]
      rw [← Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Perm.mul_apply] at this
      exact this
    exact hfx ((f ^ i).injective h3)
  have all : ∀ i : ℤ, Perm.SameCycle g x ((f ^ i) x) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact Perm.SameCycle.refl g x
    | succ n ih =>
      rw [add_comm, zpow_one_add, Perm.mul_apply]
      exact (step _ (mov _)).1 ih
    | pred n ih =>
      have e : f ((f ^ (-(n:ℤ) - 1)) x) = (f ^ (-(n:ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      apply (step _ (mov _)).2
      rw [e]
      exact ih
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases hxw : x = y
    · exact hyx hxw.symm
    · rw [go x hxw hwx.symm] at e
      exact hfx e
  · intro b hb
    by_cases e : b = w
    · subst e
      have : Perm.SameCycle g b (g b) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g b)
      rw [gw] at this
      exact this.symm
    · have hfb : f b ≠ b := by
        by_cases e' : b = y
        · subst e'; rw [h1]; exact hyx.symm
        · rw [← go b e' e]; exact hb
      obtain ⟨i, hi⟩ := hf.sameCycle hfx hfb
      rw [← hi]
      exact all i

theorem flip_triRot {V : Type} [DecidableEq V] {G : V → V → Prop} {σ : V → Perm V}
    (h : TriRot G σ) (symm : ∀ a b, G a b → G b a) (irr : ∀ a, ¬ G a a)
    {x y u w : V} (hxy : G x y) (hu : σ y x = u) (hw : σ x y = w) (huw : u ≠ w) (hn : ¬ G u w)
    (hx : σ x w ≠ y) (hy : σ y u ≠ x) :
    TriRot (flipG G x y u w) (flipR σ x y u w) := by
  have hxy' : x ≠ y := fun e => irr x (e ▸ hxy)
  have hyx : G y x := symm _ _ hxy
  have hux : u ≠ x := by rw [← hu]; exact (h.supp y x).2 hyx
  have hwy : w ≠ y := by rw [← hw]; exact (h.supp x y).2 hxy
  have hGyu : G y u := by
    apply (h.supp y u).1
    rw [← hu]
    intro e
    exact (h.supp y x).2 hyx ((σ y).injective e)
  have hGxw : G x w := by
    apply (h.supp x w).1
    rw [← hw]
    intro e
    exact (h.supp x y).2 hxy ((σ x).injective e)
  have huy : u ≠ y := fun e => irr y (e ▸ hGyu)
  have hwx : w ≠ x := fun e => irr x (e ▸ hGxw)
  have swx : σ w x = y := by
    have := h.tri y x hyx; rwa [hw] at this
  have syw : σ y w = x := by
    have := h.tri x w hGxw; rwa [swx] at this
  have suy : σ u y = x := by
    have := h.tri x y hxy; rwa [hu] at this
  have sxu : σ x u = y := by
    have := h.tri y u hGyu; rwa [suy] at this
  have suw : σ u w = w := by
    by_contra c; exact hn ((h.supp u w).1 c)
  have swu : σ w u = u := by
    by_contra c; exact hn (symm _ _ ((h.supp w u).1 c))
  obtain ⟨X1, X2, X3⟩ := l2_del (σ x) sxu hw huy
  obtain ⟨Y1, Y2, Y3⟩ := l2_del (σ y) syw hu hwx
  obtain ⟨U1, U2, U3⟩ := l2_ins (σ u) suy suw hxy'.symm hwx
  obtain ⟨W1, W2, W3⟩ := l2_ins (σ w) swx swu hxy' huy
  have ex : flipR σ x y u w x = swap y w * σ x := by simp [flipR]
  have ey : flipR σ x y u w y = swap x u * σ y := by simp [flipR, hxy'.symm]
  have eu : flipR σ x y u w u = swap w x * σ u := by simp [flipR, hux, huy]
  have ew : flipR σ x y u w w = swap u y * σ w := by simp [flipR, hwx, hwy, huw.symm]
  have eo : ∀ v, v ≠ x → v ≠ y → v ≠ u → v ≠ w → flipR σ x y u w v = σ v := by
    intro v a b c d; simp [flipR, a, b, c, d]
  rw [← ex] at X1 X2 X3
  rw [← ey] at Y1 Y2 Y3
  rw [← eu] at U1 U2 U3
  rw [← ew] at W1 W2 W3
  have same : ∀ c b, ¬ (c = x ∧ (b = u ∨ b = y)) → ¬ (c = y ∧ (b = w ∨ b = x)) →
      ¬ (c = u ∧ (b = y ∨ b = w)) → ¬ (c = w ∧ (b = x ∨ b = u)) →
      flipR σ x y u w c b = σ c b := by
    intro c b n1 n2 n3 n4
    by_cases c1 : c = x
    · subst c1
      exact X3 b (fun e => n1 ⟨rfl, Or.inl e⟩) (fun e => n1 ⟨rfl, Or.inr e⟩)
    by_cases c2 : c = y
    · subst c2
      exact Y3 b (fun e => n2 ⟨rfl, Or.inl e⟩) (fun e => n2 ⟨rfl, Or.inr e⟩)
    by_cases c3 : c = u
    · subst c3
      exact U3 b (fun e => n3 ⟨rfl, Or.inl e⟩) (fun e => n3 ⟨rfl, Or.inr e⟩)
    by_cases c4 : c = w
    · subst c4
      exact W3 b (fun e => n4 ⟨rfl, Or.inl e⟩) (fun e => n4 ⟨rfl, Or.inr e⟩)
    rw [eo c c1 c2 c3 c4]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases c1 : v = x
    · subst c1
      rw [ex, ← hw]
      exact (h.cyc v).swap_mul ((h.supp v y).2 hxy) (by rw [hw]; exact hx)
    by_cases c2 : v = y
    · subst c2
      rw [ey, ← hu]
      exact (h.cyc v).swap_mul ((h.supp v x).2 hyx) (by rw [hu]; exact hy)
    by_cases c3 : v = u
    · subst c3
      rw [eu]
      exact l2_cyc (σ v) (h.cyc v) suy suw hxy'.symm hwx
    by_cases c4 : v = w
    · subst c4
      rw [ew]
      exact l2_cyc (σ v) (h.cyc v) swx swu hxy' huy
    rw [eo v c1 c2 c3 c4]; exact h.cyc v
  · intro v a
    unfold flipG
    by_cases c1 : v = x
    · subst v
      by_cases a1 : a = u
      · subst a
        rw [X1]
        have : G x u := (h.supp x u).1 (by rw [sxu]; exact huy.symm)
        simp [this, huw.symm, huy, hux, hux.symm, hwx.symm, hxy']
      by_cases a2 : a = y
      · subst a
        rw [X2]
        simp [hux.symm, hwx.symm]
      rw [X3 a a1 a2, h.supp]
      simp [a2, hxy', hux.symm, hwx.symm]
    by_cases c2 : v = y
    · subst v
      by_cases a1 : a = w
      · subst a
        rw [Y1]
        have : G y w := (h.supp y w).1 (by rw [syw]; exact hwx.symm)
        simp [this, huw, hwx, hxy'.symm, huy.symm]
      by_cases a2 : a = x
      · subst a
        rw [Y2]
        simp [hxy'.symm, huy.symm, hwy.symm]
      rw [Y3 a a1 a2, h.supp]
      simp [a2, hxy'.symm, huy.symm, hwy.symm]
    by_cases c3 : v = u
    · subst v
      by_cases a1 : a = y
      · subst a
        rw [U1]
        have : G u y := symm _ _ hGyu
        simp [this, hwy, hux, huy]
      by_cases a2 : a = w
      · subst a
        rw [U2]
        simp [hwx.symm]
      rw [U3 a a1 a2, h.supp]
      simp [a2, hux, huy, huw]
    by_cases c4 : v = w
    · subst v
      by_cases a1 : a = x
      · subst a
        rw [W1]
        have : G w x := symm _ _ hGxw
        simp [this, hux, hwx, hwy]
      by_cases a2 : a = u
      · subst a
        rw [W2]
        simp [huy.symm]
      rw [W3 a a1 a2, h.supp]
      simp [a2, hwx, hwy, huw.symm]
    rw [eo v c1 c2 c3 c4, h.supp]
    simp [c1, c2, c3, c4]
  · intro a b hab
    rcases hab with ⟨hG, n1, n2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · rw [W2, Y1]
    · rw [U2, X1]
    by_cases s1 : a = u ∧ b = x
    · obtain ⟨e1, e2⟩ := s1; rw [e1, e2, X1, W1]
    by_cases s2 : a = w ∧ b = y
    · obtain ⟨e1, e2⟩ := s2; rw [e1, e2, Y1, U1]
    by_cases s3 : a = y ∧ b = u
    · obtain ⟨e1, e2⟩ := s3; rw [e1, e2, U1, W2]
    by_cases s4 : a = x ∧ b = w
    · obtain ⟨e1, e2⟩ := s4; rw [e1, e2, W1, U2]
    have hab : a ≠ b := fun e => irr b (e ▸ hG)
    have e1 : flipR σ x y u w b a = σ b a := by
      apply same
      · rintro ⟨c, e | e⟩
        · exact s1 ⟨e, c⟩
        · exact n2 ⟨e, c⟩
      · rintro ⟨c, e | e⟩
        · exact s2 ⟨e, c⟩
        · exact n1 ⟨e, c⟩
      · rintro ⟨c, e | e⟩
        · exact s3 ⟨e, c⟩
        · exact hn (by rw [← c, ← e]; exact symm _ _ hG)
      · rintro ⟨c, e | e⟩
        · exact s4 ⟨e, c⟩
        · exact hn (by rw [← c, ← e]; exact hG)
    have t := h.tri a b hG
    rw [e1]
    generalize σ b a = c at t ⊢
    rw [same c b]
    · exact t
    · rintro ⟨rfl, e | e⟩
      · rw [e, sxu] at t; exact s3 ⟨t.symm, e⟩
      · rw [e, hw] at t; exact s2 ⟨t.symm, e⟩
    · rintro ⟨rfl, e | e⟩
      · rw [e, syw] at t; exact s4 ⟨t.symm, e⟩
      · rw [e, hu] at t; exact s1 ⟨t.symm, e⟩
    · rintro ⟨rfl, e | e⟩
      · rw [e, suy] at t; exact n1 ⟨t.symm, e⟩
      · rw [e, suw] at t; exact hab (t.symm.trans e.symm)
    · rintro ⟨rfl, e | e⟩
      · rw [e, swx] at t; exact n2 ⟨t.symm, e⟩
      · rw [e, swu] at t; exact hab (t.symm.trans e.symm)

lemma ga_val (m k : ℕ) (hk : k < m) : ((k : ℕ) : ZMod m).val = k :=
  ZMod.val_natCast_of_lt hk

lemma ga_eq (m k : ℕ) [NeZero m] (c : ZMod m) (h : c.val = k) : c = (k : ZMod m) := by
  rw [← h, ZMod.natCast_zmod_val]

lemma ga_neg (m d : ℕ) (hd : d ≤ m) : ((m - d : ℕ) : ZMod m) = -(d : ZMod m) := by
  rw [Nat.cast_sub hd, ZMod.natCast_self, zero_sub]

lemma ga_img (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m] (x : ZMod m) :
    (x.val = d1 ∧ rhoF m d1 d2 phi (.inl x) = .inr false) ∨
    (x.val = d2 ∧ rhoF m d1 d2 phi (.inl x) = .inr true) ∨
    ((x.val = 0 ∨ x.val = 1 ∨ x.val + 1 = m) ∧ rhoF m d1 d2 phi (.inl x) = .inl x) ∨
    (x.val ≠ d1 ∧ x.val ≠ d2 ∧ inT m d1 d2 (m - x.val) ∧
      ∃ z : ZMod m, rhoF m d1 d2 phi (.inl x) = .inl z ∧ inT m d1 d2 z.val ∧
        z.val = phi (m - x.val)) := by
  have hlt : x.val < m := ZMod.val_lt x
  by_cases a : x.val = d1
  · left; exact ⟨a, by simp only [rhoF]; rw [if_pos a]⟩
  by_cases b : x.val = d2
  · right; left; exact ⟨b, by simp only [rhoF]; rw [if_neg a, if_pos b]⟩
  by_cases c : x.val = 0 ∨ x.val = 1 ∨ x.val + 1 = m
  · right; right; left; exact ⟨c, by simp only [rhoF]; rw [if_neg a, if_neg b, if_pos c]⟩
  right; right; right
  have hT : inT m d1 d2 (m - x.val) := by unfold inT; omega
  have hy := (hg.facts _ hT).1
  have hylt : phi (m - x.val) < m := by
    have := hy.2.1
    omega
  have hv := ga_val m _ hylt
  refine ⟨a, b, hT, ((phi (m - x.val) : ℕ) : ZMod m),
    by simp only [rhoF]; rw [if_neg a, if_neg b, if_neg c]; rfl, ?_, hv⟩
  rw [hv]; exact hy

lemma ga_apex (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) (b : Bool) :
    ∃ w : ZMod m, rhoF m d1 d2 phi (.inr b) = .inl w ∧
    w.val = (if b then m - d2 else m - d1) := by
  have h1 := hg.b1
  have h2 := hg.b2
  cases b
  · exact ⟨_, rfl, ga_val m _ (by omega)⟩
  · exact ⟨_, rfl, ga_val m _ (by omega)⟩

lemma ga_mixed (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m]
    (x : ZMod m) (c : Bool) : rhoF m d1 d2 phi (.inl x) ≠ rhoF m d1 d2 phi (.inr c) := by
  intro h
  have b1 := hg.b1
  have b2 := hg.b2
  obtain ⟨w, hw, hwv⟩ := ga_apex m d1 d2 phi hg c
  rw [hw] at h
  have hwn : ¬ inT m d1 d2 w.val ∧ w.val ≠ 0 ∧ w.val ≠ 1 ∧ w.val + 1 ≠ m := by
    unfold inT
    cases c <;> simp at hwv <;> omega
  rcases ga_img m d1 d2 phi hg x with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hx, e⟩ | ⟨_, _, _, z, e, hz, _⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h
    have := congrArg ZMod.val (Sum.inl.inj h)
    omega
  · rw [e] at h
    rw [Sum.inl.inj h] at hz
    exact hwn.1 hz

lemma ga_inj (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m] :
    Function.Injective (rhoF m d1 d2 phi) := by
  have b1 := hg.b1
  have b2 := hg.b2
  have ne := hg.ne
  intro v w h
  rcases v with x | b <;> rcases w with y | c
  · have hxl : x.val < m := ZMod.val_lt x
    have hyl : y.val < m := ZMod.val_lt y
    have key : x.val = y.val → (Sum.inl x : W m) = Sum.inl y := fun e => by
      rw [ZMod.val_injective _ e]
    rcases ga_img m d1 d2 phi hg x with ⟨hx, e⟩ | ⟨hx, e⟩ | ⟨hx, e⟩ | ⟨_, _, hx, z, e, hz, hzv⟩ <;>
    rcases ga_img m d1 d2 phi hg y with ⟨hy, f⟩ | ⟨hy, f⟩ | ⟨hy, f⟩ | ⟨_, _, hy, z', f, hz', hzv'⟩ <;>
    rw [e, f] at h
    · exact key (by omega)
    · cases h
    · cases h
    · cases h
    · cases h
    · exact key (by omega)
    · cases h
    · cases h
    · cases h
    · cases h
    · exact h
    · have := congrArg ZMod.val (Sum.inl.inj h)
      unfold inT at hz'
      omega
    · cases h
    · cases h
    · have := congrArg ZMod.val (Sum.inl.inj h)
      unfold inT at hz
      omega
    · have e1 := congrArg ZMod.val (Sum.inl.inj h)
      rw [hzv, hzv'] at e1
      have e2 := congrArg (fun t => phi (phi t)) e1
      simp only [(hg.facts _ hx).2.1, (hg.facts _ hy).2.1] at e2
      exact key (by omega)
  · exact absurd h (ga_mixed m d1 d2 phi hg x c)
  · exact absurd h.symm (ga_mixed m d1 d2 phi hg y b)
  · obtain ⟨w, hw, hwv⟩ := ga_apex m d1 d2 phi hg b
    obtain ⟨w', hw', hwv'⟩ := ga_apex m d1 d2 phi hg c
    rw [hw, hw'] at h
    have e := congrArg ZMod.val (Sum.inl.inj h)
    rw [hwv, hwv'] at e
    cases b <;> cases c <;> simp at e ⊢ <;> omega

lemma ga_tr_inl (m : ℕ) (a b : ZMod m) : tr m a (.inl b) = .inl (a + b) := rfl

lemma ga_tr_inr (m : ℕ) (a : ZMod m) (c : Bool) : tr m a (.inr c) = .inr c := rfl

lemma ga_tr_inv_inl (m : ℕ) (a b : ZMod m) : (tr m a)⁻¹ (.inl b) = .inl (b - a) := by
  rw [Perm.inv_eq_iff_eq, ga_tr_inl, add_sub_cancel]

lemma ga_tr_inv_inr (m : ℕ) (a : ZMod m) (c : Bool) : (tr m a)⁻¹ (.inr c) = .inr c := by
  rw [Perm.inv_eq_iff_eq, ga_tr_inr]

lemma ga_sig_inl (m d1 d2 : ℕ) (rho : Perm (W m)) (a b : ZMod m) :
    sig0 m d1 d2 rho (.inl a) (.inl b) = tr m a (rho (.inl (b - a))) := by
  simp only [sig0, Perm.mul_apply, ga_tr_inv_inl]

lemma ga_sig_inr (m d1 d2 : ℕ) (rho : Perm (W m)) (a : ZMod m) (c : Bool) :
    sig0 m d1 d2 rho (.inl a) (.inr c) = tr m a (rho (.inr c)) := by
  simp only [sig0, Perm.mul_apply, ga_tr_inv_inr]

lemma ga_move (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m]
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v) (c : ZMod m) :
    rho (.inl c) ≠ .inl c ↔ (c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val + 1 ≠ m) := by
  have b1 := hg.b1
  have b2 := hg.b2
  have hlt := ZMod.val_lt c
  rw [hrho]
  simp only [rhoF]
  split_ifs with h1 h2 h3
  · exact iff_of_true Sum.inr_ne_inl (by omega)
  · exact iff_of_true Sum.inr_ne_inl (by omega)
  · exact iff_of_false (fun h => h rfl) (by omega)
  · constructor
    · intro _; omega
    · intro _ h
      have h' := congrArg ZMod.val (Sum.inl.inj h)
      have hT : inT m d1 d2 (m - c.val) := by unfold inT; omega
      obtain ⟨hq, -, hsum⟩ := hg.facts _ hT
      have hq' := hq
      unfold inT at hq'
      rw [ga_val m _ (by omega)] at h'
      have hr := (hg.facts _ hq).1
      unfold inT at hr
      have e : m - c.val + phi (m - c.val) = m := by omega
      rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hsum
      omega

lemma ga_rho_T (m d1 d2 : ℕ) (phi : ℕ → ℕ) [NeZero m]
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v)
    (p : ZMod m) (hp : inT m d1 d2 p.val) :
    rho (.inl (-p)) = .inl ((phi p.val : ℕ) : ZMod m) := by
  have hlt := ZMod.val_lt p
  unfold inT at hp
  have h0 : p ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at hp; omega
  have hv : (-p).val = m - p.val := by rw [ZMod.neg_val, if_neg h0]
  rw [hrho]
  simp only [rhoF, hv]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e : m - (m - p.val) = p.val := by omega
  rw [e]
  rfl

lemma ga_rho_A (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hd : d1 < m)
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v) :
    rho (.inl (d1 : ZMod m)) = .inr false := by
  rw [hrho]
  simp only [rhoF, ga_val m d1 hd, if_true]

lemma ga_rho_B (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hd : d2 < m) (ne : d1 ≠ d2)
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v) :
    rho (.inl (d2 : ZMod m)) = .inr true := by
  rw [hrho]
  simp only [rhoF, ga_val m d2 hd, if_true]
  rw [if_neg ne.symm]

lemma ga_cycle (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m]
    (conn : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, inT m d1 d2 x → R (m - x) (phi x)) →
      R d1 (m - d1) → R d2 (m - d2) → R d1 d2 ∧ ∀ y, 2 ≤ y → y + 2 ≤ m → R d1 y)
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v) : rho.IsCycle := by
  have b1 := hg.b1
  have b2 := hg.b2
  have step : ∀ v w : W m, rho v = w → rho.SameCycle v w := fun v w h => by
    rw [← h]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hA : rho (pt m d1) = .inr false := ga_rho_A m d1 d2 phi (by omega) rho hrho
  have hB : rho (pt m d2) = .inr true := ga_rho_B m d1 d2 phi (by omega) hg.ne rho hrho
  have hA' : rho (.inr false) = pt m (m - d1) := by rw [hrho]; rfl
  have hB' : rho (.inr true) = pt m (m - d2) := by rw [hrho]; rfl
  have hR := conn (fun a b => rho.SameCycle (pt m a) (pt m b))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun x hx => by
      apply step
      have hx' := hx
      unfold inT at hx'
      have hv : ((m - x : ℕ) : ZMod m).val = m - x := ga_val m _ (by omega)
      have e : m - (m - x) = x := by omega
      rw [hrho]
      simp only [pt, rhoF, hv, e]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    ((step _ _ hA).trans (step _ _ hA'))
    ((step _ _ hB).trans (step _ _ hB'))
  obtain ⟨h12, hall⟩ := hR
  refine ⟨pt m d1, ?_, ?_⟩
  · rw [hA]; exact Sum.inr_ne_inl
  · rintro (x | c) hy
    · rw [ga_move m d1 d2 phi hg rho hrho] at hy
      have hlt := ZMod.val_lt x
      have h := hall x.val (by omega) (by omega)
      simpa only [pt, ZMod.natCast_zmod_val] using h
    · cases c
      · exact step _ _ hA
      · exact h12.trans (step _ _ hB)

lemma ga_pow (m : ℕ) (d : ZMod m) (k : ℕ) :
    (tr m d ^ k) (.inl 0) = .inl ((k : ZMod m) * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, ga_tr_inl]
    congr 1
    push_cast
    ring

lemma ga_tr_cycle (m d : ℕ) [NeZero m] [Fact (1 < m)] (hd : Nat.Coprime d m) :
    (tr m (d : ZMod m)).IsCycle := by
  have hu : IsUnit (d : ZMod m) := (ZMod.isUnit_iff_coprime _ _).2 hd
  refine ⟨.inl 0, ?_, ?_⟩
  · rw [ga_tr_inl, add_zero]
    intro h
    exact hu.ne_zero (Sum.inl.inj h)
  · rintro (b | c) hy
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨((b * (↑u⁻¹ : ZMod m)).val : ℤ), ?_⟩
      rw [zpow_natCast, ga_pow, ZMod.natCast_zmod_val, ← hu', Units.inv_mul_cancel_right]
    · exact absurd (ga_tr_inr m _ c) hy

lemma ga_apex_supp (m : ℕ) (d : ZMod m) (hd : d ≠ 0) (u : W m) (c : Bool) :
    tr m d u ≠ u ↔ G0 m (.inr c) u := by
  cases u with
  | inl b =>
    rw [ga_tr_inl]
    simp only [G0, ne_eq, iff_true, Sum.inl.injEq]
    intro h
    exact hd (by simpa using h)
  | inr e => simp [ga_tr_inr, G0]

lemma ga_triRot (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) [NeZero m] [Fact (1 < m)]
    (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v) (hc : rho.IsCycle) :
    TriRot (G0 m) (sig0 m d1 d2 rho) := by
  have b1 := hg.b1
  have b2 := hg.b2
  have neA : (d1 : ZMod m) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).2 hg.c1).ne_zero
  have neB : (d2 : ZMod m) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).2 hg.c2).ne_zero
  have hA : rho (.inr false) = .inl (-(d1 : ZMod m)) := by
    rw [hrho, ← ga_neg m d1 (by omega)]; rfl
  have hB : rho (.inr true) = .inl (-(d2 : ZMod m)) := by
    rw [hrho, ← ga_neg m d2 (by omega)]; rfl
  have rA := ga_rho_A m d1 d2 phi (by omega) rho hrho
  have rB := ga_rho_B m d1 d2 phi (by omega) hg.ne rho hrho
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | c)
    · exact hc.conj
    · cases c
      · exact ga_tr_cycle m _ hg.c1
      · exact ga_tr_cycle m _ hg.c2
  · rintro (a | c) u
    · cases u with
      | inl b =>
        have key : sig0 m d1 d2 rho (.inl a) (.inl b) ≠ .inl b ↔
            rho (.inl (b - a)) ≠ .inl (b - a) := by
          rw [ga_sig_inl, not_iff_not]
          conv_lhs => rw [show (Sum.inl b : W m) = tr m a (.inl (b - a)) by rw [ga_tr_inl, add_sub_cancel]]
          exact (tr m a).injective.eq_iff
        rw [key, ga_move m d1 d2 phi hg rho hrho]
        have h0 : (b - a).val = 0 ↔ b - a = 0 := ZMod.val_eq_zero _
        have h1 : (b - a).val = 1 ↔ b - a = 1 := by
          constructor
          · intro h; rw [ga_eq m 1 _ h, Nat.cast_one]
          · intro h; rw [h, ZMod.val_one]
        have h2 : (b - a).val + 1 = m ↔ b - a = -1 := by
          have e : ((m - 1 : ℕ) : ZMod m) = -1 := by
            rw [ga_neg m 1 (by omega), Nat.cast_one]
          constructor
          · intro h; rw [ga_eq m (m - 1) (b - a) (by omega), e]
          · intro h; rw [h, ← e, ga_val m _ (by omega)]; omega
        simp only [G0, ne_eq, h0, h1, h2]
      | inr c =>
        simp only [G0, iff_true]
        rw [ga_sig_inr]
        cases c
        · rw [hA, ga_tr_inl]; simp
        · rw [hB, ga_tr_inl]; simp
    · cases c
      · exact ga_apex_supp m _ neA u false
      · exact ga_apex_supp m _ neB u true
  · rintro (a | c) (b | e) h
    · have hab : sig0 m d1 d2 rho (.inl b) (.inl a) = tr m b (rho (.inl (a - b))) :=
        ga_sig_inl _ _ _ _ _ _
      rw [hab]
      by_cases c1 : a - b = (d1 : ZMod m)
      · rw [c1, rA, ga_tr_inr]
        show tr m _ (.inl b) = .inl a
        rw [ga_tr_inl, ← c1, sub_add_cancel]
      by_cases c3 : a - b = (d2 : ZMod m)
      · rw [c3, rB, ga_tr_inr]
        show tr m _ (.inl b) = .inl a
        rw [ga_tr_inl, ← c3, sub_add_cancel]
      simp only [G0] at h
      obtain ⟨g0, g1, g2⟩ := h
      have hp : inT m d1 d2 (b - a).val := by
        have hlt := ZMod.val_lt (b - a)
        have n0 : (b - a).val ≠ 0 := fun h => g0 ((ZMod.val_eq_zero _).1 h)
        have n1 : (b - a).val ≠ 1 := fun h => g1 (by rw [ga_eq m 1 _ h, Nat.cast_one])
        have n2 : (b - a).val + 1 ≠ m := fun h => g2 (by
          rw [ga_eq m (m - 1) (b - a) (by omega), ga_neg m 1 (by omega), Nat.cast_one])
        have n3 : (b - a).val + d1 ≠ m := fun h => c1 (by
          have := ga_eq m (m - d1) (b - a) (by omega)
          rw [ga_neg m d1 (by omega)] at this
          linear_combination (-1 : ZMod m) * this)
        have n4 : (b - a).val + d2 ≠ m := fun h => c3 (by
          have := ga_eq m (m - d2) (b - a) (by omega)
          rw [ga_neg m d2 (by omega)] at this
          linear_combination (-1 : ZMod m) * this)
        unfold inT; omega
      have r1 := ga_rho_T m d1 d2 phi rho hrho (b - a) hp
      rw [neg_sub] at r1
      rw [r1, ga_tr_inl]
      obtain ⟨hq, -, hsum⟩ := hg.facts _ hp
      have hq' := hq
      unfold inT at hq'
      have hqv := ga_val m (phi (b - a).val) (by omega)
      have r2 := ga_rho_T m d1 d2 phi rho hrho ((phi (b - a).val : ℕ) : ZMod m) (by rw [hqv]; exact hq)
      rw [hqv] at r2
      rw [ga_sig_inl, sub_add_cancel_left, r2, ga_tr_inl]
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hsum)
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val] at hz
      congr 1
      linear_combination hz
    · cases e
      · have hw : sig0 m d1 d2 rho (.inr false) (.inl a) = .inl ((d1 : ZMod m) + a) := rfl
        rw [hw, ga_sig_inr, hA, ga_tr_inl]
        congr 1
        ring
      · have hw : sig0 m d1 d2 rho (.inr true) (.inl a) = .inl ((d2 : ZMod m) + a) := rfl
        rw [hw, ga_sig_inr, hB, ga_tr_inl]
        congr 1
        ring
    · cases c
      · rw [ga_sig_inr, hA, ga_tr_inl, ga_sig_inl]
        have e1 : b - (b + -(d1 : ZMod m)) = (d1 : ZMod m) := by ring
        rw [e1, rA, ga_tr_inr]
      · rw [ga_sig_inr, hB, ga_tr_inl, ga_sig_inl]
        have e1 : b - (b + -(d2 : ZMod m)) = (d2 : ZMod m) := by ring
        rw [e1, rB, ga_tr_inr]
    · exact h.elim

theorem g_base (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi)
    (conn : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, inT m d1 d2 x → R (m - x) (phi x)) →
      R d1 (m - d1) → R d2 (m - d2) → R d1 d2 ∧ ∀ y, 2 ≤ y → y + 2 ≤ m → R d1 y) :
    ∃ rho : Perm (W m), (∀ v, rho v = rhoF m d1 d2 phi v) ∧ TriRot (G0 m) (sig0 m d1 d2 rho) := by
  have b1 := hg.b1
  have b2 := hg.b2
  have ne := hg.ne
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨by omega⟩
  let rho : Perm (W m) :=
    Equiv.ofBijective (rhoF m d1 d2 phi) (Finite.injective_iff_bijective.1 (ga_inj m d1 d2 phi hg))
  have hrho : ∀ v, rho v = rhoF m d1 d2 phi v := fun v => rfl
  exact ⟨rho, hrho, ga_triRot m d1 d2 phi hg rho hrho (ga_cycle m d1 d2 phi hg conn rho hrho)⟩

lemma gb_add (m a b c : ℕ) (h : Ad m a b c) :
    ((a : ℕ) : ZMod m) + ((b : ℕ) : ZMod m) = ((c : ℕ) : ZMod m) := by
  rw [← Nat.cast_add]
  rcases h with h | h
  · rw [h]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma gb_pt_inj (m a b : ℕ) (ha : a < m) (hb : b < m) : pt m a = pt m b ↔ a = b := by
  unfold pt
  rw [Sum.inl.injEq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma gb_ne (m a b : ℕ) (ha : a < m) (hb : b < m) (h : a ≠ b) : pt m a ≠ pt m b :=
  fun c => h ((gb_pt_inj m a b ha hb).1 c)

lemma gb_tr (m a b c : ℕ) (h : Ad m a b c) : tr m ((a : ℕ) : ZMod m) (pt m b) = pt m c :=
  congrArg Sum.inl (gb_add m a b c h)

lemma gb_base (m d1 d2 : ℕ) (rho : Perm (W m)) (a b d r c : ℕ)
    (hd : Ad m a d b) (hr : rho (pt m d) = pt m r) (hc : Ad m a r c) :
    sig0 m d1 d2 rho (pt m a) (pt m b) = pt m c := by
  have h1 : (tr m ((a : ℕ) : ZMod m))⁻¹ (pt m b) = pt m d := by
    rw [Perm.inv_eq_iff_eq]; exact (gb_tr m a d b hd).symm
  show tr m ((a : ℕ) : ZMod m) (rho ((tr m ((a : ℕ) : ZMod m))⁻¹ (pt m b))) = pt m c
  rw [h1, hr, gb_tr m a r c hc]

lemma gb_apex (m d1 d2 : ℕ) (rho : Perm (W m)) (a : ℕ) (e : Bool) (k c : ℕ)
    (hr : rho (.inr e) = pt m k) (hc : Ad m a k c) :
    sig0 m d1 d2 rho (pt m a) (.inr e) = pt m c := by
  have h1 : (tr m ((a : ℕ) : ZMod m))⁻¹ (.inr e) = .inr e := by
    rw [Perm.inv_eq_iff_eq]; rfl
  show tr m ((a : ℕ) : ZMod m) (rho ((tr m ((a : ℕ) : ZMod m))⁻¹ (.inr e))) = pt m c
  rw [h1, hr, gb_tr m a k c hc]

lemma gb_rho (m d1 d2 : ℕ) (phi : ℕ → ℕ) (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v)
    (l t : ℕ) (ht : inT m d1 d2 t) (h : l + t = m) : rho (pt m l) = pt m (phi t) := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have hl : l < m := by omega
  have hv : ((l : ℕ) : ZMod m).val = l := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl]
  have h1 : l ≠ d1 := by omega
  have h2 : l ≠ d2 := by omega
  have h3 : ¬ (l = 0 ∨ l = 1 ∨ l + 1 = m) := by omega
  have h4 : m - l = t := by omega
  rw [hrho]
  show rhoF m d1 d2 phi (.inl ((l : ℕ) : ZMod m)) = _
  simp only [rhoF, hv]
  rw [if_neg h1, if_neg h2, if_neg h3, h4]

lemma gb_G0 (m a b : ℕ) (ha : a < m) (hb : b < m) :
    G0 m (pt m a) (pt m b) ↔ a ≠ b ∧ ¬ (a+1 = b ∨ (a+1 = m ∧ b = 0)) ∧ ¬ (b+1 = a ∨ (b+1 = m ∧ a = 0)) := by
  have step : ∀ a b : ℕ, a < m → b < m →
      ((b : ZMod m) - (a : ZMod m) = 1 ↔ (a+1 = b ∨ (a+1 = m ∧ b = 0))) := by
    intro a b ha hb
    rw [sub_eq_iff_eq_add', ← Nat.cast_one (R := ZMod m), ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
    rcases (show a + 1 < m ∨ a + 1 = m by omega) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [h, Nat.mod_self]; omega
  have h0 : (b : ZMod m) - (a : ZMod m) = 0 ↔ a = b := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact eq_comm
  have h2 : (b : ZMod m) - (a : ZMod m) = -1 ↔ (b+1 = a ∨ (b+1 = m ∧ a = 0)) := by
    rw [← step b a hb ha, ← neg_sub, neg_inj]
  unfold pt G0
  simp only [Ne, h0, h2, step a b ha hb]

lemma gb_G0s (m : ℕ) : ∀ a b, G0 m a b → G0 m b a := by
  rintro (a | a) (b | b) h
  · obtain ⟨h0, h1, h2⟩ := h
    refine ⟨fun e => h0 ?_, fun e => h2 ?_, fun e => h1 ?_⟩
    · rw [← neg_sub, e, neg_zero]
    · rw [← neg_sub, e]
    · rw [← neg_sub, e, neg_neg]
  all_goals exact h

lemma gb_G0i (m : ℕ) : ∀ a, ¬ G0 m a a := by
  rintro (a | a) h
  · exact h.1 (sub_self a)
  · exact h

lemma gb_fs {V : Type} {G : V → V → Prop} (x y u w : V) (h : ∀ a b, G a b → G b a) :
    ∀ a b, flipG G x y u w a b → flipG G x y u w b a := by
  rintro a b (⟨g, n1, n2⟩ | ⟨p, q⟩ | ⟨p, q⟩)
  · exact Or.inl ⟨h a b g, fun c => n2 ⟨c.2, c.1⟩, fun c => n1 ⟨c.2, c.1⟩⟩
  · exact Or.inr (Or.inr ⟨q, p⟩)
  · exact Or.inr (Or.inl ⟨q, p⟩)

lemma gb_fi {V : Type} {G : V → V → Prop} (x y u w : V) (h : ∀ a, ¬ G a a) (huw : u ≠ w) :
    ∀ a, ¬ flipG G x y u w a a := by
  rintro a (⟨g, _⟩ | ⟨p, q⟩ | ⟨p, q⟩)
  · exact h a g
  · exact huw (p.symm.trans q)
  · exact huw (q.symm.trans p)

lemma gb_R {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w v : V)
    (h1 : v ≠ x) (h2 : v ≠ y) (h3 : v ≠ u) (h4 : v ≠ w) : flipR σ x y u w v = σ v := by
  simp [flipR, h1, h2, h3, h4]

lemma gb_Ru {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w : V)
    (h1 : u ≠ x) (h2 : u ≠ y) : flipR σ x y u w u = swap w x * σ u := by
  simp [flipR, h1, h2]

lemma gb_Rw {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w : V)
    (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ u) : flipR σ x y u w w = swap u y * σ w := by
  simp [flipR, h1, h2, h3]

lemma gb_side {V : Type} {G : V → V → Prop} {σ : V → Perm V} (h : TriRot G σ) (v a b c : V)
    (hab : σ v a = b) (ne : a ≠ b) (hc : G v c) (ca : c ≠ a) (cb : c ≠ b) : σ v b ≠ a := by
  intro hba
  have h1 : σ v a ≠ a := by rw [hab]; exact ne.symm
  have h2 : σ v c ≠ c := (h.supp v c).2 hc
  obtain ⟨i, hi⟩ := (h.cyc v).exists_zpow_eq h1 h2
  have ia : (σ v)⁻¹ a = b := by rw [Perm.inv_eq_iff_eq]; exact hba.symm
  have ib : (σ v)⁻¹ b = a := by rw [Perm.inv_eq_iff_eq]; exact hab.symm
  have key : ∀ n : ℤ, (σ v ^ n) a = a ∨ (σ v ^ n) a = b := by
    intro n
    induction n with
    | zero => left; rfl
    | succ k ih =>
      rw [add_comm, zpow_one_add, Perm.mul_apply]
      rcases ih with ih | ih <;> rw [ih]
      · exact Or.inr hab
      · exact Or.inl hba
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      rcases ih with ih | ih <;> rw [ih]
      · exact Or.inr ia
      · exact Or.inl ib
  rcases key i with k | k
  · exact ca (hi.symm.trans k)
  · exact cb (hi.symm.trans k)

lemma gb_taut (B R1 R1' F1 F1' R3 R3' F3 F3' : Prop) (h1 : R1 → B) (h1' : R1' → B) (h3 : R3 → B) (h3' : R3' → B)
    (d : F3 → ¬ R3 ∧ ¬ R3') (d' : F3' → ¬ R3 ∧ ¬ R3') (e : F1 → ¬ R3 ∧ ¬ R3') (e' : F1' → ¬ R3 ∧ ¬ R3') :
    (((((B ∧ ¬ R1 ∧ ¬ R1') ∨ F1 ∨ F1') ∨ R1 ∨ R1') ∧ ¬ R3 ∧ ¬ R3') ∨ F3 ∨ F3') ∨ R3 ∨ R3' ↔
      B ∨ F1 ∨ F1' ∨ F3 ∨ F3' := by
  by_cases r1 : R1 <;> by_cases r1' : R1' <;> by_cases r3 : R3 <;> by_cases r3' : R3' <;> simp_all [or_assoc]

lemma gb_path (m d1 P Q e x x' q q' r r' : ℕ) (em : e < m) (qm : q < m) (q'm : q' < m) (xm : x < m)
    (x'm : x' < m) (rm : r < m) (r'm : r' < m)
    (hP : (x = P ∧ x' = P + 1) ∨ (x = P + 1 ∧ x' = P)) (hQ : (r = Q ∧ r' = Q + 1) ∨ (r = Q + 1 ∧ r' = Q))
    (hd : d1 = Q + 1) (hxx : x' ≠ x) (hrr : r' ≠ r) (g1 : G0 m (pt m 0) (pt m e)) (hqq : G0 m (pt m q) (pt m q'))
    (x'q : x' ≠ q) (xq : x ≠ q) (rq : r ≠ q) (r'q : r' ≠ q) :
    PathCompl m P Q (flipG (flipG (flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x))
      (.inr false) (pt m d1) (pt m 0) (pt m e)) (pt m q) (pt m q') (pt m r') (pt m r))
      (.inr true) (pt m (P+1)) (pt m q) (pt m q')) := by
  have m0 : 0 < m := by omega
  have dm : d1 < m := by
    have := hQ
    omega
  have zm : P + 1 < m := by omega
  have nA : ∀ a (c : Bool), pt m a ≠ .inr c := fun a c => Sum.inl_ne_inr
  have nA' : ∀ a (c : Bool), (.inr c : W m) ≠ pt m a := fun a c => Sum.inr_ne_inl
  have nAB : (.inr false : W m) ≠ .inr true := by simp
  have pA : ∀ k, pt m k ≠ .inr false := fun k => nA _ _
  have pB : ∀ k, pt m k ≠ .inr true := fun k => nA _ _
  have pA' : ∀ k, (.inr false : W m) ≠ pt m k := fun k => nA' _ _
  have pB' : ∀ k, (.inr true : W m) ≠ pt m k := fun k => nA' _ _
  constructor
  · intro a b ha hb
    have key : flipG (flipG (flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e))
          (pt m q) (pt m q') (pt m r') (pt m r)) (.inr true) (pt m (P+1)) (pt m q) (pt m q') (pt m a) (pt m b) ↔
        G0 m (pt m a) (pt m b) ∨ (a = x' ∧ b = x) ∨ (a = x ∧ b = x') ∨ (a = r' ∧ b = r) ∨ (a = r ∧ b = r') := by
      have k1 : a = 0 ∧ b = e → G0 m (pt m a) (pt m b) := fun h => by rw [h.1, h.2]; exact g1
      have k2 : a = e ∧ b = 0 → G0 m (pt m a) (pt m b) := fun h => by rw [h.1, h.2]; exact gb_G0s m _ _ g1
      have k3 : a = q ∧ b = q' → G0 m (pt m a) (pt m b) := fun h => by rw [h.1, h.2]; exact hqq
      have k4 : a = q' ∧ b = q → G0 m (pt m a) (pt m b) := fun h => by rw [h.1, h.2]; exact gb_G0s m _ _ hqq
      unfold flipG
      simp (disch := assumption) only [gb_pt_inj, pA, pB, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or]
      refine gb_taut _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 ?_ ?_ ?_ ?_
      · exact fun h => ⟨fun c => r'q (h.1.symm.trans c.1), fun c => rq (h.2.symm.trans c.2)⟩
      · exact fun h => ⟨fun c => rq (h.1.symm.trans c.1), fun c => r'q (h.2.symm.trans c.2)⟩
      · exact fun h => ⟨fun c => x'q (h.1.symm.trans c.1), fun c => xq (h.2.symm.trans c.2)⟩
      · exact fun h => ⟨fun c => xq (h.1.symm.trans c.1), fun c => x'q (h.2.symm.trans c.2)⟩
    rw [key, gb_G0 m a b ha hb]
    clear key x'q xq rq r'q g1 hqq em qm q'm xm x'm rm r'm dm zm m0
    constructor
    · rintro (⟨h, h1, h2⟩ | h | h | h | h)
      · refine ⟨h, Or.inl ?_⟩
        rintro (c | c | c | c)
        · exact h1 (Or.inl c)
        · exact h2 (Or.inl c)
        · exact h1 (Or.inr c)
        · exact h2 (Or.inr c)
      · refine ⟨fun c => hxx (h.1.symm.trans (c.trans h.2)), Or.inr ?_⟩
        rcases hP with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inr (Or.inl ⟨h.1.trans k2, h.2.trans k1⟩)
        · exact Or.inl ⟨h.1.trans k2, h.2.trans k1⟩
      · refine ⟨fun c => hxx (h.2.symm.trans (c.symm.trans h.1)), Or.inr ?_⟩
        rcases hP with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inl ⟨h.1.trans k1, h.2.trans k2⟩
        · exact Or.inr (Or.inl ⟨h.1.trans k1, h.2.trans k2⟩)
      · refine ⟨fun c => hrr (h.1.symm.trans (c.trans h.2)), Or.inr ?_⟩
        rcases hQ with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.1.trans k2, h.2.trans k1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.1.trans k2, h.2.trans k1⟩))
      · refine ⟨fun c => hrr (h.2.symm.trans (c.symm.trans h.1)), Or.inr ?_⟩
        rcases hQ with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h.1.trans k1, h.2.trans k2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h.1.trans k1, h.2.trans k2⟩))
    · clear hxx hrr
      rintro ⟨h, hc | hc⟩
      · exact Or.inl ⟨h, fun c => hc (by clear * - c; omega), fun c => hc (by clear * - c; omega)⟩
      · refine Or.inr ?_
        rcases hc with hc | hc | hc | hc
        · clear hQ; omega
        · clear hQ; omega
        · clear hP; omega
        · clear hP; omega
  · intro a ha
    have g : G0 m (.inr false) (pt m a) ∧ G0 m (pt m a) (.inr false) := ⟨trivial, trivial⟩
    rw [← hd]
    unfold flipG
    simp (disch := assumption) only [g, gb_pt_inj, pA, pA', pB, nAB, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or, and_self, not_true_eq_false]
  · intro a ha
    have g : G0 m (.inr true) (pt m a) ∧ G0 m (pt m a) (.inr true) := ⟨trivial, trivial⟩
    unfold flipG
    simp (disch := assumption) only [g, gb_pt_inj, pA, pB', pB, nAB.symm, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or, and_self, not_true_eq_false]
  · intro c c'
    have g : ¬ G0 m (.inr c) (.inr c') := fun h => h
    unfold flipG
    simp only [g, nA', false_and, and_false, or_false, not_false_eq_true]

theorem g_patch (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) (e f x x' q q' r r' P Q : ℕ)
    (hp : Pins m d1 d2 phi e f x x' q q' r r' P Q) (rho : Perm (W m)) (hrho : ∀ v, rho v = rhoF m d1 d2 phi v)
    (h : TriRot (G0 m) (sig0 m d1 d2 rho))
    (flip_triRot : ∀ {G : W m → W m → Prop} {σ : W m → Perm (W m)}, TriRot G σ →
      (∀ a b, G a b → G b a) → (∀ a, ¬ G a a) → ∀ {x y u w : W m}, G x y → σ y x = u → σ x y = w →
      u ≠ w → ¬ G u w → σ x w ≠ y → σ y u ≠ x → TriRot (flipG G x y u w) (flipR σ x y u w)) :
    ∃ G σ, TriRot G σ ∧ PathCompl m P Q G := by
  have he := hp.he
  have hf := hp.hf
  have h3 := hp.h3
  have h6 := hp.h6
  have Te := hp.Te.1
  have Te' := hp.Te.2
  have Tf := hp.Tf.1
  have Tf' := hp.Tf.2
  have hlt := hp.lt
  have hd := hp.hd
  have b1 := hg.b1
  have b2 := hg.b2
  have hP := hp.hP
  have hQ := hp.hQ
  have eT : 2 ≤ e ∧ e + 2 ≤ m := ⟨Te.1, Te.2.1⟩
  have fT : 2 ≤ f ∧ f + 2 ≤ m := ⟨Tf.1, Tf.2.1⟩
  unfold Ad at he hf h3 h6
  have xm : x < m := by omega
  have x'm : x' < m := by omega
  have rm : r < m := by omega
  have r'm : r' < m := by omega
  have em : e < m := by omega
  have dm : d1 < m := by omega
  have zm : P + 1 < m := hlt.1
  have qm : q < m := hlt.2.1
  have q'm : q' < m := hlt.2.2
  have m0 : 0 < m := by omega
  have nx : ∀ a b, a < m → b < m → a ≠ b → pt m a ≠ pt m b := gb_ne m
  have nA : ∀ a (c : Bool), pt m a ≠ .inr c := fun a c => Sum.inl_ne_inr
  have nA' : ∀ a (c : Bool), (.inr c : W m) ≠ pt m a := fun a c => Sum.inr_ne_inl
  have nAB : (.inr false : W m) ≠ .inr true := by simp
  have rA : rho (.inr false) = pt m (m - d1) := by rw [hrho]; rfl
  have rB : rho (.inr true) = pt m (m - d2) := by rw [hrho]; rfl
  have B := fun a b d r c => gb_base m d1 d2 rho a b d r c
  have v1 : sig0 m d1 d2 rho (pt m e) (pt m 0) = pt m x' :=
    B _ _ (m - e) (phi e) _ (Or.inr (by omega)) (gb_rho m d1 d2 phi rho hrho _ _ Te (by omega)) (hp.h2 |> fun h => by
      unfold Ad at h ⊢; omega)
  have v2 : sig0 m d1 d2 rho (pt m 0) (pt m e) = pt m x :=
    B _ _ e (phi (m - e)) _ (Or.inl (by omega)) (gb_rho m d1 d2 phi rho hrho _ _ Te' (by omega))
      (Or.inl (by rw [hp.h1]; omega))
  have v5 : sig0 m d1 d2 rho (pt m d1) (.inr false) = pt m 0 :=
    gb_apex m d1 d2 rho _ _ _ _ rA (Or.inr (by omega))
  have v6 : sig0 m d1 d2 rho (.inr false) (pt m d1) = pt m e := gb_tr m _ _ _ hp.he
  have v9 : sig0 m d1 d2 rho (pt m q') (pt m q) = pt m r' :=
    B _ _ (m - f) (phi f) _ (by unfold Ad; omega) (gb_rho m d1 d2 phi rho hrho _ _ Tf (by omega)) hp.h5
  have v10 : sig0 m d1 d2 rho (pt m q) (pt m q') = pt m r :=
    B _ _ f (phi (m - f)) _ (by unfold Ad; omega) (gb_rho m d1 d2 phi rho hrho _ _ Tf' (by omega)) hp.h4
  have v13 : sig0 m d1 d2 rho (pt m (P+1)) (.inr true) = pt m q :=
    gb_apex m d1 d2 rho _ _ _ _ rB (by unfold Ad; omega)
  have v14 : sig0 m d1 d2 rho (.inr true) (pt m (P+1)) = pt m q' :=
    gb_tr m _ _ _ (by unfold Ad; omega)
  clear he hf h3 h6 Te Te' Tf Tf'
  have hxx : x' ≠ x := by clear * - hP; omega
  have hrr : r' ≠ r := by clear * - hQ; omega
  have hz : x' = P+1 ∨ x = P+1 := by clear * - hP; omega
  have hqq : G0 m (pt m q) (pt m q') := by
    have h3 := hp.h3
    unfold Ad at h3
    exact (gb_G0 m q q' qm q'm).2 (by clear * - h3 fT qm q'm; omega)
  have nqq : q ≠ q' := ((gb_G0 m q q' qm q'm).1 hqq).1
  have g1 : G0 m (pt m 0) (pt m e) := (gb_G0 m 0 e m0 em).2 (by clear * - eT; omega)
  have e0 : e ≠ 0 := by clear * - eT; omega
  obtain ⟨d0, d1e, d2e, d3, d4, d5, d6, d7, d8, q0, qe, qP, qP1, qQ, qQ1, p0, pe, pP, pP1, pQ, pQ1⟩ := hp.dis
  have de : d1 ≠ e := by clear * - hd d5; omega
  have d10 : d1 ≠ 0 := by clear * - hd; omega
  have qd : q ≠ d1 := by clear * - hd qQ1; omega
  have pd : q' ≠ d1 := by clear * - hd pQ1; omega
  have zd : P+1 ≠ d1 := by clear * - hd d6; omega
  have x0 : x ≠ 0 := by clear * - hP d0; omega
  have x'0 : x' ≠ 0 := by clear * - hP d0; omega
  have xe : x ≠ e := by clear * - hP d1e d2e; omega
  have x'e : x' ≠ e := by clear * - hP d1e d2e; omega
  have xq : x ≠ q := by clear * - hP qP qP1; omega
  have x'q : x' ≠ q := by clear * - hP qP qP1; omega
  have xd : x ≠ d1 := by clear * - hP hd d6 d8; omega
  have x'd : x' ≠ d1 := by clear * - hP hd d6 d8; omega
  have r0 : r ≠ 0 := by clear * - hQ d3; omega
  have r'0 : r' ≠ 0 := by clear * - hQ d3; omega
  have re : r ≠ e := by clear * - hQ d4 d5; omega
  have r'e : r' ≠ e := by clear * - hQ d4 d5; omega
  have rq : r ≠ q := by clear * - hQ qQ qQ1; omega
  have r'q : r' ≠ q := by clear * - hQ qQ qQ1; omega
  have rq' : r ≠ q' := by clear * - hQ pQ pQ1; omega
  have rz : r ≠ P+1 := by clear * - hQ d6 d7; omega
  have r'z : r' ≠ P+1 := by clear * - hQ d6 d7; omega
  have rx : r ≠ x := by clear * - hP hQ d6 d7 d8; omega
  have rx' : r ≠ x' := by clear * - hP hQ d6 d7 d8; omega
  have r'x : r' ≠ x := by clear * - hP hQ d6 d7 d8; omega
  have r'x' : r' ≠ x' := by clear * - hP hQ d6 d7 d8; omega
  -- flip 1
  have n1 : pt m x' ≠ pt m x := nx _ _ x'm xm hxx
  have s1 := gb_fs (pt m 0) (pt m e) (pt m x') (pt m x) (gb_G0s m)
  have i1 := gb_fi (pt m 0) (pt m e) (pt m x') (pt m x) (gb_G0i m) n1
  have t1 := flip_triRot h (gb_G0s m) (gb_G0i m)
    (x := pt m 0) (y := pt m e) (u := pt m x') (w := pt m x)
    g1 v1 v2 n1 (fun c => by rw [gb_G0 m x' x x'm xm] at c; clear * - c hP; omega)
    (gb_side h (pt m 0) (pt m e) (pt m x) (.inr false) v2 (nx _ _ em xm xe.symm) trivial (nA' _ _) (nA' _ _))
    (gb_side h (pt m e) (pt m 0) (pt m x') (.inr false) v1 (nx _ _ m0 x'm x'0.symm) trivial (nA' _ _) (nA' _ _))
  -- flip 2
  set σ1 := flipR (sig0 m d1 d2 rho) (pt m 0) (pt m e) (pt m x') (pt m x) with hσ1
  have e1A : ∀ c : Bool, σ1 (.inr c) = sig0 m d1 d2 rho (.inr c) := fun c =>
    gb_R _ _ _ _ _ _ (nA' _ _) (nA' _ _) (nA' _ _) (nA' _ _)
  have e1 : ∀ a, a < m → a ≠ 0 → a ≠ e → a ≠ x' → a ≠ x →
      σ1 (pt m a) = sig0 m d1 d2 rho (pt m a) := fun a ha k1 k2 k3 k4 =>
    gb_R _ _ _ _ _ _ (nx _ _ ha m0 k1) (nx _ _ ha em k2) (nx _ _ ha x'm k3) (nx _ _ ha xm k4)
  have e1d : σ1 (pt m d1) = sig0 m d1 d2 rho (pt m d1) :=
    e1 _ dm d10 de x'd.symm xd.symm
  have n2 : pt m 0 ≠ pt m e := nx _ _ m0 em e0.symm
  have s2 := gb_fs (.inr false) (pt m d1) (pt m 0) (pt m e) s1
  have i2 := gb_fi (.inr false) (pt m d1) (pt m 0) (pt m e) i1 n2
  have g2 : flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x) (.inr false) (pt m d1) :=
    Or.inl ⟨trivial, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩
  have w2a : σ1 (pt m d1) (.inr false) = pt m 0 := by rw [e1d, v5]
  have w2b : σ1 (.inr false) (pt m d1) = pt m e := by rw [e1A, v6]
  have t2 := flip_triRot t1 s1 i1
    (x := .inr false) (y := pt m d1) (u := pt m 0) (w := pt m e)
    g2 w2a w2b n2
    (by
      rintro (⟨_, c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩)
      · exact c ⟨rfl, rfl⟩
      · exact nx 0 x' m0 x'm x'0.symm c
      · exact nx 0 x m0 xm x0.symm c)
    (gb_side t1 (.inr false) (pt m d1) (pt m e) (pt m 0) w2b (nx _ _ dm em de)
      (Or.inl ⟨trivial, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩)
      (nx _ _ m0 dm d10.symm) (nx _ _ m0 em e0.symm))
    (gb_side t1 (pt m d1) (.inr false) (pt m 0) (.inr true) w2a (nA' _ _)
      (Or.inl ⟨trivial, fun c => nA' _ _ c.2, fun c => nA' _ _ c.2⟩) nAB.symm (nA' _ _))
  -- flip 3
  set σ2 := flipR σ1 (.inr false) (pt m d1) (pt m 0) (pt m e) with hσ2
  have e2 : ∀ a, a < m → a ≠ d1 → a ≠ 0 → a ≠ e → σ2 (pt m a) = σ1 (pt m a) :=
    fun a ha k1 k2 k3 => gb_R _ _ _ _ _ _ (nA _ _) (nx _ _ ha dm k1) (nx _ _ ha m0 k2) (nx _ _ ha em k3)
  have e2q : σ2 (pt m q) = sig0 m d1 d2 rho (pt m q) := by
    rw [e2 _ qm qd q0 qe, e1 _ qm q0 qe x'q.symm xq.symm]
  have x'p : x' ≠ q' := by clear * - hP pP pP1; omega
  have xp : x ≠ q' := by clear * - hP pP pP1; omega
  have e2q' : σ2 (pt m q') = sig0 m d1 d2 rho (pt m q') := by
    rw [e2 _ q'm pd p0 pe, e1 _ q'm p0 pe x'p.symm xp.symm]
  have n3 : pt m r' ≠ pt m r := nx _ _ r'm rm hrr
  have s3 := gb_fs (pt m q) (pt m q') (pt m r') (pt m r) s2
  have i3 := gb_fi (pt m q) (pt m q') (pt m r') (pt m r) i2 n3
  have g3 : flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e)
      (pt m q) (pt m q') := by
    refine Or.inl ⟨Or.inl ⟨hqq, ?_, ?_⟩, fun c => nA _ _ c.1, fun c => nA _ _ c.2⟩
    · exact fun c => nx q 0 qm m0 q0 c.1
    · exact fun c => nx q e qm em qe c.1
  have m3 : ¬ flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e)
      (pt m r') (pt m r) := by
    rintro (⟨(⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩), _⟩ | ⟨c, _⟩ | ⟨c, _⟩)
    · rw [gb_G0 m r' r r'm rm] at c; clear * - c hQ; omega
    · exact nx r' x' r'm x'm r'x' c
    · exact nx r' x r'm xm r'x c
    · exact nx r' 0 r'm m0 r'0 c
    · exact nx r' e r'm em r'e c
  have w3a : σ2 (pt m q') (pt m q) = pt m r' := by rw [e2q', v9]
  have w3b : σ2 (pt m q) (pt m q') = pt m r := by rw [e2q, v10]
  have gB : ∀ a, flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e)
      (pt m a) (.inr true) := fun a =>
    Or.inl ⟨Or.inl ⟨trivial, fun c => nA' _ _ c.2, fun c => nA' _ _ c.2⟩, fun c => nA _ _ c.1,
      fun c => nAB.symm c.2⟩
  have t3 := flip_triRot t2 s2 i2
    (x := pt m q) (y := pt m q') (u := pt m r') (w := pt m r)
    g3 w3a w3b n3 m3
    (gb_side t2 (pt m q) (pt m q') (pt m r) (.inr true) w3b (nx _ _ q'm rm rq'.symm) (gB q) (nA' _ _) (nA' _ _))
    (gb_side t2 (pt m q') (pt m q) (pt m r') (.inr true) w3a (nx _ _ qm r'm r'q.symm) (gB q') (nA' _ _) (nA' _ _))
  -- flip 4
  set σ3 := flipR σ2 (pt m q) (pt m q') (pt m r') (pt m r) with hσ3
  have e3B : σ3 (.inr true) = sig0 m d1 d2 rho (.inr true) := by
    have a : σ3 (.inr true) = σ2 (.inr true) := gb_R _ _ _ _ _ _ (nA' _ _) (nA' _ _) (nA' _ _) (nA' _ _)
    have b : σ2 (.inr true) = σ1 (.inr true) := gb_R _ _ _ _ _ _ nAB.symm (nA' _ _) (nA' _ _) (nA' _ _)
    rw [a, b, e1A]
  have e3z : σ3 (pt m (P+1)) (.inr true) = pt m q := by
    have a : σ3 (pt m (P+1)) = σ2 (pt m (P+1)) :=
      gb_R _ _ _ _ _ _ (nx _ _ zm qm qP1.symm) (nx _ _ zm q'm pP1.symm) (nx _ _ zm r'm r'z.symm)
        (nx _ _ zm rm rz.symm)
    rw [a, e2 _ zm zd (Nat.succ_ne_zero P) d2e]
    rcases hz with k | k
    · have b : σ1 (pt m x') = swap (pt m x) (pt m 0) * sig0 m d1 d2 rho (pt m x') :=
        gb_Ru _ _ _ _ _ (nx _ _ x'm m0 x'0) (nx _ _ x'm em x'e)
      rw [k] at b
      rw [b, Perm.mul_apply, v13]
      exact swap_apply_of_ne_of_ne (nx _ _ qm xm xq.symm) (nx _ _ qm m0 q0)
    · have b : σ1 (pt m x) = swap (pt m x') (pt m e) * sig0 m d1 d2 rho (pt m x) :=
        gb_Rw _ _ _ _ _ (nx _ _ xm m0 x0) (nx _ _ xm em xe) n1.symm
      rw [k] at b
      rw [b, Perm.mul_apply, v13]
      exact swap_apply_of_ne_of_ne (nx _ _ qm x'm x'q.symm) (nx _ _ qm em qe)
  have w4b : σ3 (.inr true) (pt m (P+1)) = pt m q' := by rw [e3B, v14]
  have n4 : pt m q ≠ pt m q' := nx _ _ qm q'm nqq
  have gB3 : ∀ a, a < m → flipG (flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e))
      (pt m q) (pt m q') (pt m r') (pt m r) (.inr true) (pt m a) := fun a _ =>
    Or.inl ⟨Or.inl ⟨Or.inl ⟨trivial, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩,
      fun c => nAB.symm c.1, fun c => nA' _ _ c.1⟩, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩
  have gA : flipG (flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e))
      (pt m q) (pt m q') (pt m r') (pt m r) (pt m (P+1)) (.inr false) :=
    Or.inl ⟨Or.inl ⟨Or.inl ⟨trivial, fun c => nA' _ _ c.2, fun c => nA' _ _ c.2⟩,
      fun c => nA _ _ c.1, fun c => nx (P+1) d1 zm dm zd c.1⟩, fun c => nA' _ _ c.2, fun c => nA' _ _ c.2⟩
  have m4 : ¬ flipG (flipG (flipG (G0 m) (pt m 0) (pt m e) (pt m x') (pt m x)) (.inr false) (pt m d1) (pt m 0) (pt m e))
      (pt m q) (pt m q') (pt m r') (pt m r) (pt m q) (pt m q') := by
    rintro (⟨_, c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩)
    · exact c ⟨rfl, rfl⟩
    · exact nx q r' qm r'm r'q.symm c
    · exact nx q r qm rm rq.symm c
  have t4 := flip_triRot t3 s3 i3
    (x := .inr true) (y := pt m (P+1)) (u := pt m q) (w := pt m q')
    (gB3 _ zm) e3z w4b n4 m4
    (gb_side t3 (.inr true) (pt m (P+1)) (pt m q') (pt m q) w4b (nx _ _ zm q'm pP1.symm) (gB3 _ qm)
      (nx _ _ qm zm qP1) n4)
    (gb_side t3 (pt m (P+1)) (.inr true) (pt m q) (.inr false) e3z (nA' _ _) gA nAB (nA' _ _))
  exact ⟨_, _, t4, gb_path m d1 P Q e x x' q q' r r' em qm q'm xm x'm rm r'm hP hQ hd hxx hrr g1 hqq x'q xq rq r'q⟩

theorem gc_pt_inj (m a b : ℕ) (ha : a < m) (hb : b < m) : pt m a = pt m b ↔ a = b := by
  unfold pt
  rw [Sum.inl.injEq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem gc_transfer {V W : Type} (e : W ≃ V) (G : V → V → Prop) (H : W → W → Prop)
    (hH : ∀ i j, H i j ↔ G (e i) (e j)) (σ : V → Perm V) (h : TriRot G σ) :
    TriRot H (fun i => e.symm.permCongrHom (σ (e i))) := by
  have key : ∀ (p : Perm V) (x : W), e.symm.permCongrHom p x = e.symm (p (e x)) := fun p x => rfl
  have ne : ∀ (p : Perm V) (x : W), e.symm.permCongrHom p x ≠ x ↔ p (e x) ≠ e x := by
    intro p x
    rw [key, Ne, Ne, e.symm_apply_eq]
  constructor
  · intro v
    obtain ⟨x, hx, hc⟩ := h.cyc (e v)
    refine ⟨e.symm x, ?_, ?_⟩
    · rw [ne, e.apply_symm_apply]; exact hx
    · intro y hy
      rw [ne] at hy
      obtain ⟨k, hk⟩ := hc hy
      refine ⟨k, ?_⟩
      rw [← map_zpow, key, e.apply_symm_apply, hk, e.symm_apply_apply]
  · intro v u
    rw [ne, hH]
    exact h.supp _ _
  · intro u v huv
    simp only [key, e.apply_symm_apply]
    rw [h.tri _ _ ((hH _ _).1 huv), e.symm_apply_apply]

theorem gc_main (m P Q k : ℕ) [NeZero m] (R : ℕ → ℕ → Prop) (f : ℕ → W m)
    (hc : ∀ i, i < m+2 → (∃ a, a < m ∧ f i = pt m a ∧ R i a) ∨ (i = k ∧ f i = .inr true) ∨ (i = k+1 ∧ f i = .inr false))
    (hR : ∀ i j a, R i a → R j a → i < m+2 → j < m+2 → i = j)
    (hpp : ∀ i j a b, i < m+2 → j < m+2 → a < m → b < m → R i a → R j b →
      ((i ≠ j ∧ i+1 ≠ j ∧ j+1 ≠ i) ↔ a ≠ b ∧
    (¬ (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = m ∧ b = 0) ∨ (b + 1 = m ∧ a = 0)) ∨
      (a = P ∧ b = P + 1) ∨ (a = P + 1 ∧ b = P) ∨ (a = Q ∧ b = Q + 1) ∨ (a = Q + 1 ∧ b = Q))))
    (hpA : ∀ i a, i < m+2 → a < m → R i a → ((k+1 ≠ i ∧ k+1+1 ≠ i ∧ i+1 ≠ k+1) ↔ a ≠ Q+1))
    (hpB : ∀ i a, i < m+2 → a < m → R i a → ((k ≠ i ∧ k+1 ≠ i ∧ i+1 ≠ k) ↔ a ≠ P+1))
    (G : W m → W m → Prop) (hG : PathCompl m P Q G) (σ : W m → Perm (W m)) (h : TriRot G σ) :
    ∃ τ : Fin (m + 2) → Perm (Fin (m + 2)), TriRot (adj (m + 2)) τ := by
  have hA : ∀ a (z : Bool), pt m a ≠ .inr z := fun a z => by simp [pt]
  have hinj : Function.Injective (fun i : Fin (m+2) => f i.val) := by
    intro i j e
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only at e
    rcases hc i.val hi with ⟨a, ha, ei, ca⟩ | ⟨ci, ei⟩ | ⟨ci, ei⟩ <;>
    rcases hc j.val hj with ⟨b, hb, ej, cb⟩ | ⟨cj, ej⟩ | ⟨cj, ej⟩ <;>
    rw [ei, ej] at e
    · rw [gc_pt_inj m a b ha hb] at e
      subst e
      exact hR _ _ _ ca cb hi hj
    · exact absurd e (hA _ _)
    · exact absurd e (hA _ _)
    · exact absurd e.symm (hA _ _)
    · omega
    · simp at e
    · exact absurd e.symm (hA _ _)
    · simp at e
    · omega
  have hcard : Fintype.card (Fin (m+2)) = Fintype.card (W m) := by
    rw [Fintype.card_fin, Fintype.card_sum, ZMod.card, Fintype.card_bool]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  refine ⟨_, gc_transfer (Equiv.ofBijective _ hbij) G (adj (m+2)) (fun i j => ?_) σ h⟩
  show adj (m+2) i j ↔ G (f i.val) (f j.val)
  have hi := i.isLt
  have hj := j.isLt
  unfold adj
  rw [Ne, Fin.ext_iff]
  rcases hc i.val hi with ⟨a, ha, ei, ca⟩ | ⟨ci, ei⟩ | ⟨ci, ei⟩ <;>
  rcases hc j.val hj with ⟨b, hb, ej, cb⟩ | ⟨cj, ej⟩ | ⟨cj, ej⟩ <;>
  rw [ei, ej]
  · rw [hG.pp a b ha hb]
    exact hpp _ _ a b hi hj ha hb ca cb
  · rw [(hG.pB a ha).2, cj]
    have := hpB _ a hi ha ca
    omega
  · rw [(hG.pA a ha).2, cj]
    have := hpA _ a hi ha ca
    omega
  · rw [(hG.pB b hb).1, ci]
    exact hpB _ b hj hb cb
  · simp only [hG.pAB, iff_false]; omega
  · simp only [hG.pAB, iff_false]; omega
  · rw [(hG.pA b hb).1, ci]
    exact hpA _ b hj hb cb
  · simp only [hG.pAB, iff_false]; omega
  · simp only [hG.pAB, iff_false]; omega

set_option maxHeartbeats 2000000 in
theorem g_fin (m P Q : ℕ) (hP : P + 1 < m) (hQ : Q + 1 < m) (h1 : P ≠ Q) (h2 : P + 1 ≠ Q) (h3 : P ≠ Q + 1)
    (G : W m → W m → Prop) (hG : PathCompl m P Q G) (σ : W m → Perm (W m)) (h : TriRot G σ) :
    ∃ τ : Fin (m + 2) → Perm (Fin (m + 2)), TriRot (adj (m + 2)) τ := by
  have : NeZero m := ⟨by omega⟩
  rcases Nat.lt_or_ge P Q with hlt | hge
  · have hlt : P + 2 ≤ Q := by omega
    clear h1 h2 h3
    refine gc_main m P Q (Q-P)
      (fun i a => (i < Q-P ∧ a + i = Q) ∨ (Q-P+2 ≤ i ∧ a+1 = i+P) ∨ (Q-P+2 ≤ i ∧ a+1+m = i+P))
      (fun i => if i < Q-P then pt m (Q-i) else if i = Q-P then .inr true else if i = Q-P+1 then .inr false
        else if i+P-1 < m then pt m (i+P-1) else pt m (i+P-1-m)) ?_ ?_ ?_ ?_ ?_ G hG σ h
    · intro i hi
      split_ifs with c1 c2 c3 c4
      · exact .inl ⟨_, by omega, rfl, by omega⟩
      · exact .inr (.inl ⟨c2, rfl⟩)
      · exact .inr (.inr ⟨c3, rfl⟩)
      · exact .inl ⟨_, by omega, rfl, by omega⟩
      · exact .inl ⟨_, by omega, rfl, by omega⟩
    · intro i j a x y hi hj; omega
    · intro i j a b hi hj ha hb x y
      rcases x with x | x | x <;> rcases y with y | y | y <;>
      (constructor
       · intro d
         refine ⟨by omega, ?_⟩
         by_cases c : (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = m ∧ b = 0) ∨ (b + 1 = m ∧ a = 0))
         · refine Or.inr ?_
           obtain ⟨d1, d2, d3⟩ := d
           rcases c with c | c | c | c
           · by_cases e : a = P
             · exact .inl ⟨e, by clear d1 d2 d3; omega⟩
             by_cases e' : a = Q
             · exact .inr (.inr (.inl ⟨e', by clear d1 d2 d3; omega⟩))
             exfalso; clear d1; omega
           · by_cases e : b = P
             · exact .inr (.inl ⟨by clear d1 d2 d3; omega, e⟩)
             by_cases e' : b = Q
             · exact .inr (.inr (.inr ⟨by clear d1 d2 d3; omega, e'⟩))
             exfalso; clear d1; omega
           · exfalso; clear d1; omega
           · exfalso; clear d1; omega
         · exact Or.inl c
       · rintro ⟨d, c | c | c | c | c⟩
         · simp only [not_or] at c
           obtain ⟨c1, c2, c3, c4⟩ := c
           refine ⟨by clear c1 c2 c3 c4; omega, fun e => ?_, fun e => ?_⟩
           · by_cases k : a = 0
             · clear c2 c3; omega
             by_cases k' : b = 0
             · clear c1 c4; omega
             clear c3 c4; omega
           · by_cases k : a = 0
             · clear c2 c3; omega
             by_cases k' : b = 0
             · clear c1 c4; omega
             clear c3 c4; omega
         all_goals (refine ⟨?_, ?_, ?_⟩ <;> omega))
    · intro i a hi ha x
      rcases x with x | x | x <;> omega
    · intro i a hi ha x
      rcases x with x | x | x <;> omega
  · have hlt : Q + 2 ≤ P := by omega
    clear h1 h2 h3 hge
    refine gc_main m P Q (Q+m-P)
      (fun i a => (i ≤ Q ∧ a + i = Q) ∨ (Q < i ∧ i < Q+m-P ∧ a+i = m+Q) ∨ (Q+m-P+2 ≤ i ∧ a+1+m = i+P))
      (fun i => if i ≤ Q then pt m (Q-i) else if i < Q+m-P then pt m (m+Q-i) else if i = Q+m-P then .inr true
        else if i = Q+m-P+1 then .inr false else pt m (i+P-1-m)) ?_ ?_ ?_ ?_ ?_ G hG σ h
    · intro i hi
      split_ifs with c1 c2 c3 c4
      · exact .inl ⟨_, by omega, rfl, by omega⟩
      · exact .inl ⟨_, by omega, rfl, by omega⟩
      · exact .inr (.inl ⟨c3, rfl⟩)
      · exact .inr (.inr ⟨c4, rfl⟩)
      · exact .inl ⟨_, by omega, rfl, by omega⟩
    · intro i j a x y hi hj; omega
    · intro i j a b hi hj ha hb x y
      rcases x with x | x | x <;> rcases y with y | y | y <;>
      (constructor
       · intro d
         refine ⟨by omega, ?_⟩
         by_cases c : (a + 1 = b ∨ b + 1 = a ∨ (a + 1 = m ∧ b = 0) ∨ (b + 1 = m ∧ a = 0))
         · refine Or.inr ?_
           obtain ⟨d1, d2, d3⟩ := d
           rcases c with c | c | c | c
           · by_cases e : a = P
             · exact .inl ⟨e, by clear d1 d2 d3; omega⟩
             by_cases e' : a = Q
             · exact .inr (.inr (.inl ⟨e', by clear d1 d2 d3; omega⟩))
             exfalso; clear d1; omega
           · by_cases e : b = P
             · exact .inr (.inl ⟨by clear d1 d2 d3; omega, e⟩)
             by_cases e' : b = Q
             · exact .inr (.inr (.inr ⟨by clear d1 d2 d3; omega, e'⟩))
             exfalso; clear d1; omega
           · exfalso; clear d1; omega
           · exfalso; clear d1; omega
         · exact Or.inl c
       · rintro ⟨d, c | c | c | c | c⟩
         · simp only [not_or] at c
           obtain ⟨c1, c2, c3, c4⟩ := c
           refine ⟨by clear c1 c2 c3 c4; omega, fun e => ?_, fun e => ?_⟩
           · by_cases k : a = 0
             · clear c2 c3; omega
             by_cases k' : b = 0
             · clear c1 c4; omega
             clear c3 c4; omega
           · by_cases k : a = 0
             · clear c2 c3; omega
             by_cases k' : b = 0
             · clear c1 c4; omega
             clear c3 c4; omega
         all_goals (refine ⟨?_, ?_, ?_⟩ <;> omega))
    · intro i a hi ha x
      rcases x with x | x | x <;> omega
    · intro i a hi ha x
      rcases x with x | x | x <;> omega

lemma cop_small (d m a b c : ℕ) (hc : 1 ≤ c ∧ c ≤ 6) (h : a*d = b*m + c ∨ b*m = a*d + c)
    (h2 : ¬ (d % 2 = 0 ∧ m % 2 = 0)) (h3 : ¬ (d % 3 = 0 ∧ m % 3 = 0) ∧ ¬ (d % 5 = 0 ∧ m % 5 = 0 ∧ c = 5)) :
    Nat.Coprime d m := by
  refine Nat.coprime_of_dvd ?_
  intro p hp h1 h2'
  have hpc : p ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (h2'.mul_left b)).1 (h ▸ h1.mul_left a)
    · exact (Nat.dvd_add_right (h1.mul_left a)).1 (h ▸ h2'.mul_left b)
  have hle := Nat.le_of_dvd (by omega) hpc
  have := hp.two_le
  have h7 : p ≤ 6 := by omega
  interval_cases p
  · omega
  · omega
  · exact absurd hp (by decide)
  · omega
  · exact absurd hp (by decide)


namespace P2a

private def phi (s x : ℕ) : ℕ :=
  if x < 6*s then
   if x < 3*s+1 then
    if x < 2*s-2 then
     if x < 5 then
      if x = 2 then 10*s else
      if x = 4 then 8*s-2 else
      if x = 3 then 10*s+1 else
      x
     else
      if 5 ≤ x ∧ x ≤ 2*s-5 ∧ (x-(5))%2 = 0 then 9*s-2 - 1*((x-(5))/2) else
      if 6 ≤ x ∧ x ≤ 2*s-6 ∧ (x-(6))%2 = 0 then 7*s-4 - 1*((x-(6))/2) else
      if x = 2*s-4 then 3 else
      if x = 2*s-3 then 4*s+3 else
      x
    else
     if x < 2*s+2 then
      if x = 2*s-2 then 2 else
      if x = 2*s-1 then 12*s-2 else
      if x = 2*s then 5*s-1 else
      if x = 2*s+1 then 3*s else
      x
     else
      if 2*s+2 ≤ x ∧ x ≤ 3*s-3 then 5 + 2*((3*s-3-x)) else
      if x = 3*s then 7*s-1 else
      if x = 3*s-2 then 4*s else
      if x = 3*s-1 then 4*s+1 else
      x
   else
    if x < 4*s+3 then
     if x < 4*s-2 then
      if 3*s+2 ≤ x ∧ x ≤ 4*s-4 then 12*s-6 - 2*((x-(3*s+2))) else
      if x = 3*s+1 then 9*s+3 else
      if x = 4*s-3 then 10*s-1 else
      x
     else
      if x = 4*s-2 then 4 else
      if x = 4*s+2 then 12*s-3 else
      if x = 4*s then 5*s+2 else
      if x = 4*s+1 then 5*s else
      x
    else
     if x < 5*s+1 then
      if 4*s+4 ≤ x ∧ x ≤ 5*s-2 then 6 + 2*((5*s-2-x)) else
      if x = 4*s+3 then 6*s else
      if x = 5*s-1 then 5*s+1 else
      if x = 5*s then 3*s-1 else
      x
     else
      if 5*s+3 ≤ x ∧ x ≤ 6*s-2 then 12*s-5 - 2*((x-(5*s+3))) else
      if x = 5*s+1 then 2*s else
      if x = 5*s+2 then 3*s-2 else
      if x = 6*s-1 then 9*s-1 else
      x
  else
   if x < 9*s+1 then
    if x < 7*s+2 then
     if x < 7*s-2 then
      if 6*s+2 ≤ x ∧ x ≤ 7*s-4 then 5*s-2 - 1*((7*s-4-x)) else
      if x = 6*s then 2*s-3 else
      if x = 7*s-3 then 8*s+2 else
      x
     else
      if x = 7*s-1 then 2*s+1 else
      if x = 7*s-2 then 7*s else
      if x = 7*s then 10*s+2 else
      if x = 7*s+1 then 8*s-1 else
      x
    else
     if x < 8*s+2 then
      if 7*s+2 ≤ x ∧ x ≤ 8*s-3 then 5*s+3 + 1*((x-(7*s+2))) else
      if x = 8*s-2 then 4*s-2 else
      if x = 8*s+1 then 4*s+2 else
      if x = 8*s-1 then 9*s else
      x
     else
      if 8*s+3 ≤ x ∧ x ≤ 9*s-2 then 3*s-3 - 1*((9*s-2-x)) else
      if x = 9*s-1 then 9*s+2 else
      if x = 8*s+2 then 9*s+1 else
      if x = 9*s then 7*s+1 else
      x
   else
    if x < 10*s+2 then
     if x < 9*s+4 then
      if x = 9*s+3 then 12*s-4 else
      if x = 9*s+2 then 6*s-1 else
      if x = 9*s+1 then 7*s-3 else
      x
     else
      if 9*s+4 ≤ x ∧ x ≤ 10*s-2 then 3*s+2 + 1*((x-(9*s+4))) else
      if x = 10*s then 2*s-2 else
      if x = 10*s+1 then 2*s-4 else
      if x = 10*s-1 then 10*s+4 else
      x
    else
     if x < 10*s+5 then
      if x = 10*s+3 then 2*s-1 else
      if x = 10*s+4 then 4*s-3 else
      if x = 10*s+2 then 7*s-2 else
      x
     else
      if 10*s+6 ≤ x ∧ x ≤ 12*s-6 ∧ (12*s-6-x)%2 = 0 then 9*s+4 + 1*((12*s-6-x)/2) else
      if 10*s+5 ≤ x ∧ x ≤ 12*s-5 ∧ (12*s-5-x)%2 = 0 then 7*s+2 + 1*((12*s-5-x)/2) else
      if x = 12*s-2 then 10*s+3 else
      if x = 12*s-3 then 8*s+1 else
      if x = 12*s-4 then 3*s+1 else
      x

lemma sg (s : ℕ) (hs : 6 ≤ s) : phi s (8*s) = 8*s := by
  unfold phi
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 4 refine (if_neg (by omega)).trans ?_
  rfl

lemma l0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-4) :
    phi s (3*s-3 - 1*j) = 5 + 2*j ∧ phi s (5 + 2*j) = 9*s-2 - 1*j ∧ phi s (9*s-2 - 1*j) = 3*s-3 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s+2 + 1*j) = 12*s-6 - 2*j ∧ phi s (12*s-6 - 2*j) = 9*s+4 + 1*j ∧ phi s (9*s+4 + 1*j) = 3*s+2 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-4) :
    phi s (5*s+3 + 1*j) = 12*s-5 - 2*j ∧ phi s (12*s-5 - 2*j) = 7*s+2 + 1*j ∧ phi s (7*s+2 + 1*j) = 5*s+3 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (5*s-2 - 1*j) = 6 + 2*j ∧ phi s (6 + 2*j) = 7*s-4 - 1*j ∧ phi s (7*s-4 - 1*j) = 5*s-2 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma c0 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2) = 10*s ∧ phi s (10*s) = 2*s-2 ∧ phi s (2*s-2) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c1 (s : ℕ) (hs : 6 ≤ s) :
    phi s (12*s-2) = 10*s+3 ∧ phi s (10*s+3) = 2*s-1 ∧ phi s (2*s-1) = 12*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c2 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s-2) = 4*s-2 ∧ phi s (4*s-2) = 4 ∧ phi s (4) = 8*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c3 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s+2) = 12*s-3 ∧ phi s (12*s-3) = 8*s+1 ∧ phi s (8*s+1) = 4*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c4 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3) = 10*s+1 ∧ phi s (10*s+1) = 2*s-4 ∧ phi s (2*s-4) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c5 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-3) = 4*s+3 ∧ phi s (4*s+3) = 6*s ∧ phi s (6*s) = 2*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c6 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s) = 5*s-1 ∧ phi s (5*s-1) = 5*s+1 ∧ phi s (5*s+1) = 2*s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c7 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s+1) = 3*s ∧ phi s (3*s) = 7*s-1 ∧ phi s (7*s-1) = 2*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c8 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s-2) = 4*s ∧ phi s (4*s) = 5*s+2 ∧ phi s (5*s+2) = 3*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c9 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s-1) = 4*s+1 ∧ phi s (4*s+1) = 5*s ∧ phi s (5*s) = 3*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c10 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+1) = 9*s+3 ∧ phi s (9*s+3) = 12*s-4 ∧ phi s (12*s-4) = 3*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c11 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s-3) = 10*s-1 ∧ phi s (10*s-1) = 10*s+4 ∧ phi s (10*s+4) = 4*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c12 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s-1) = 9*s-1 ∧ phi s (9*s-1) = 9*s+2 ∧ phi s (9*s+2) = 6*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c13 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s-3) = 8*s+2 ∧ phi s (8*s+2) = 9*s+1 ∧ phi s (9*s+1) = 7*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c14 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s-2) = 7*s ∧ phi s (7*s) = 10*s+2 ∧ phi s (10*s+2) = 7*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c15 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+1) = 8*s-1 ∧ phi s (8*s-1) = 9*s ∧ phi s (9*s) = 7*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

private def F (s x : ℕ) : Prop := inT (12*s) (6*s-1) (8*s+1) (phi s x) ∧ phi s (phi s (phi s x)) = x ∧ (x + phi s x + phi s (phi s x)) % (12*s) = 0

lemma cyc {s a b c : ℕ} (h : phi s a = b ∧ phi s b = c ∧ phi s c = a) (ha : inT (12*s) (6*s-1) (8*s+1) a) (hb : inT (12*s) (6*s-1) (8*s+1) b) (hc : inT (12*s) (6*s-1) (8*s+1) c)
    (hsum : a+b+c = 12*s ∨ a+b+c = 2*(12*s)) : F s a ∧ F s b ∧ F s c := by
  obtain ⟨hab, hbc, hca⟩ := h
  have hm : (a+b+c) % (12*s) = 0 := by
    rcases hsum with h | h
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]
  unfold F
  refine ⟨?_, ?_, ?_⟩
  · rw [hab, hbc, hca]; exact ⟨hb, rfl, hm⟩
  · rw [hbc, hca, hab]; refine ⟨hc, rfl, ?_⟩
    rw [show b+c+a = a+b+c by omega]; exact hm
  · rw [hca, hab, hbc]; refine ⟨ha, rfl, ?_⟩
    rw [show c+a+b = a+b+c by omega]; exact hm

lemma fl0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-4) : F s (3*s-3 - 1*j) ∧ F s (5 + 2*j) ∧ F s (9*s-2 - 1*j) :=
  cyc (l0 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s+2 + 1*j) ∧ F s (12*s-6 - 2*j) ∧ F s (9*s+4 + 1*j) :=
  cyc (l1 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-4) : F s (5*s+3 + 1*j) ∧ F s (12*s-5 - 2*j) ∧ F s (7*s+2 + 1*j) :=
  cyc (l2 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (5*s-2 - 1*j) ∧ F s (6 + 2*j) ∧ F s (7*s-4 - 1*j) :=
  cyc (l3 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc0 (s : ℕ) (hs : 6 ≤ s) : F s (2) ∧ F s (10*s) ∧ F s (2*s-2) :=
  cyc (c0 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc1 (s : ℕ) (hs : 6 ≤ s) : F s (12*s-2) ∧ F s (10*s+3) ∧ F s (2*s-1) :=
  cyc (c1 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc2 (s : ℕ) (hs : 6 ≤ s) : F s (8*s-2) ∧ F s (4*s-2) ∧ F s (4) :=
  cyc (c2 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc3 (s : ℕ) (hs : 6 ≤ s) : F s (4*s+2) ∧ F s (12*s-3) ∧ F s (8*s+1) :=
  cyc (c3 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc4 (s : ℕ) (hs : 6 ≤ s) : F s (3) ∧ F s (10*s+1) ∧ F s (2*s-4) :=
  cyc (c4 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc5 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-3) ∧ F s (4*s+3) ∧ F s (6*s) :=
  cyc (c5 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc6 (s : ℕ) (hs : 6 ≤ s) : F s (2*s) ∧ F s (5*s-1) ∧ F s (5*s+1) :=
  cyc (c6 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc7 (s : ℕ) (hs : 6 ≤ s) : F s (2*s+1) ∧ F s (3*s) ∧ F s (7*s-1) :=
  cyc (c7 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc8 (s : ℕ) (hs : 6 ≤ s) : F s (3*s-2) ∧ F s (4*s) ∧ F s (5*s+2) :=
  cyc (c8 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc9 (s : ℕ) (hs : 6 ≤ s) : F s (3*s-1) ∧ F s (4*s+1) ∧ F s (5*s) :=
  cyc (c9 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc10 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+1) ∧ F s (9*s+3) ∧ F s (12*s-4) :=
  cyc (c10 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc11 (s : ℕ) (hs : 6 ≤ s) : F s (4*s-3) ∧ F s (10*s-1) ∧ F s (10*s+4) :=
  cyc (c11 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc12 (s : ℕ) (hs : 6 ≤ s) : F s (6*s-1) ∧ F s (9*s-1) ∧ F s (9*s+2) :=
  cyc (c12 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc13 (s : ℕ) (hs : 6 ≤ s) : F s (7*s-3) ∧ F s (8*s+2) ∧ F s (9*s+1) :=
  cyc (c13 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc14 (s : ℕ) (hs : 6 ≤ s) : F s (7*s-2) ∧ F s (7*s) ∧ F s (10*s+2) :=
  cyc (c14 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc15 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+1) ∧ F s (8*s-1) ∧ F s (9*s) :=
  cyc (c15 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fs (s : ℕ) (hs : 6 ≤ s) : F s (8*s) := by
  unfold F
  rw [sg s hs, sg s hs, sg s hs]
  refine ⟨(by unfold inT; omega), rfl, ?_⟩
  rw [show 8*s + (8*s) + (8*s) = 2*(12*s) by omega, Nat.mul_mod_left]

/-- Every label lies on a ladder or in the core. -/
lemma cov (s : ℕ) (hs : 6 ≤ s) (P : ℕ → Prop)
    (h0 : ∀ j, j < s-4 → P (3*s-3 - 1*j) ∧ P (5 + 2*j) ∧ P (9*s-2 - 1*j))
    (h1 : ∀ j, j < s-5 → P (3*s+2 + 1*j) ∧ P (12*s-6 - 2*j) ∧ P (9*s+4 + 1*j))
    (h2 : ∀ j, j < s-4 → P (5*s+3 + 1*j) ∧ P (12*s-5 - 2*j) ∧ P (7*s+2 + 1*j))
    (h3 : ∀ j, j < s-5 → P (5*s-2 - 1*j) ∧ P (6 + 2*j) ∧ P (7*s-4 - 1*j))
    (k0 : P (2)) (k1 : P (10*s)) (k2 : P (2*s-2)) (k3 : P (12*s-2)) (k4 : P (10*s+3)) (k5 : P (2*s-1)) (k6 : P (8*s-2)) (k7 : P (4*s-2)) (k8 : P (4)) (k9 : P (4*s+2)) (k10 : P (12*s-3)) (k11 : P (8*s+1)) (k12 : P (3)) (k13 : P (10*s+1)) (k14 : P (2*s-4)) (k15 : P (2*s-3)) (k16 : P (4*s+3)) (k17 : P (6*s)) (k18 : P (2*s)) (k19 : P (5*s-1)) (k20 : P (5*s+1)) (k21 : P (2*s+1)) (k22 : P (3*s)) (k23 : P (7*s-1)) (k24 : P (3*s-2)) (k25 : P (4*s)) (k26 : P (5*s+2)) (k27 : P (3*s-1)) (k28 : P (4*s+1)) (k29 : P (5*s)) (k30 : P (3*s+1)) (k31 : P (9*s+3)) (k32 : P (12*s-4)) (k33 : P (4*s-3)) (k34 : P (10*s-1)) (k35 : P (10*s+4)) (k36 : P (6*s-1)) (k37 : P (9*s-1)) (k38 : P (9*s+2)) (k39 : P (7*s-3)) (k40 : P (8*s+2)) (k41 : P (9*s+1)) (k42 : P (7*s-2)) (k43 : P (7*s)) (k44 : P (10*s+2)) (k45 : P (7*s+1)) (k46 : P (8*s-1)) (k47 : P (9*s)) (k48 : P (8*s)) (k49 : P (6*s+1)) (k50 : P (4*s-1))
    (x : ℕ) (hlo : 2 ≤ x) (hx : x + 2 ≤ 12*s) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 2*s-5) ∨ (2*s-5 ≤ x ∧ x < 2*s+2) ∨ (2*s+2 ≤ x ∧ x < 3*s-2) ∨ (3*s-2 ≤ x ∧ x < 3*s+2) ∨ (3*s+2 ≤ x ∧ x < 4*s-3) ∨ (4*s-3 ≤ x ∧ x < 4*s+4) ∨ (4*s+4 ≤ x ∧ x < 5*s-1) ∨ (5*s-1 ≤ x ∧ x < 5*s+3) ∨ (5*s+3 ≤ x ∧ x < 6*s-1) ∨ (6*s-1 ≤ x ∧ x < 6*s+2) ∨ (6*s+2 ≤ x ∧ x < 7*s-3) ∨ (7*s-3 ≤ x ∧ x < 7*s+2) ∨ (7*s+2 ≤ x ∧ x < 8*s-2) ∨ (8*s-2 ≤ x ∧ x < 8*s+3) ∨ (8*s+3 ≤ x ∧ x < 9*s-1) ∨ (9*s-1 ≤ x ∧ x < 9*s+4) ∨ (9*s+4 ≤ x ∧ x < 10*s-1) ∨ (10*s-1 ≤ x ∧ x < 10*s+6) ∨ (10*s+6 ≤ x ∧ x < 12*s-5) ∨ (12*s-5 ≤ x ∧ x < 12*s-1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
    · exact cst k0 e.symm
    · exact cst k12 e.symm
    · exact cst k8 e.symm
    · exact cst (h0 (0) (by omega)).2.1 (by omega)
  · rcases (show (x-(5))%2 = 0 ∨ (x-(5))%2 = 1 by omega) with hq | hq
    · exact cst (h0 ((x-(5))/2) (by omega)).2.1 (by omega)
    · exact cst (h3 ((x-(6))/2) (by omega)).2.1 (by omega)
  · rcases (show x = 2*s-5 ∨ x = 2*s-4 ∨ x = 2*s-3 ∨ x = 2*s-2 ∨ x = 2*s-1 ∨ x = 2*s ∨ x = 2*s+1 by omega) with e | e | e | e | e | e | e
    · exact cst (h0 (s-5) (by omega)).2.1 (by omega)
    · exact cst k14 e.symm
    · exact cst k15 e.symm
    · exact cst k2 e.symm
    · exact cst k5 e.symm
    · exact cst k18 e.symm
    · exact cst k21 e.symm
  · exact cst (h0 ((3*s-3-x)) (by omega)).1 (by omega)
  · rcases (show x = 3*s-2 ∨ x = 3*s-1 ∨ x = 3*s ∨ x = 3*s+1 by omega) with e | e | e | e
    · exact cst k24 e.symm
    · exact cst k27 e.symm
    · exact cst k22 e.symm
    · exact cst k30 e.symm
  · exact cst (h1 ((x-(3*s+2))) (by omega)).1 (by omega)
  · rcases (show x = 4*s-3 ∨ x = 4*s-2 ∨ x = 4*s-1 ∨ x = 4*s ∨ x = 4*s+1 ∨ x = 4*s+2 ∨ x = 4*s+3 by omega) with e | e | e | e | e | e | e
    · exact cst k33 e.symm
    · exact cst k7 e.symm
    · exact cst k50 e.symm
    · exact cst k25 e.symm
    · exact cst k28 e.symm
    · exact cst k9 e.symm
    · exact cst k16 e.symm
  · exact cst (h3 ((5*s-2-x)) (by omega)).1 (by omega)
  · rcases (show x = 5*s-1 ∨ x = 5*s ∨ x = 5*s+1 ∨ x = 5*s+2 by omega) with e | e | e | e
    · exact cst k19 e.symm
    · exact cst k29 e.symm
    · exact cst k20 e.symm
    · exact cst k26 e.symm
  · exact cst (h2 ((x-(5*s+3))) (by omega)).1 (by omega)
  · rcases (show x = 6*s-1 ∨ x = 6*s ∨ x = 6*s+1 by omega) with e | e | e
    · exact cst k36 e.symm
    · exact cst k17 e.symm
    · exact cst k49 e.symm
  · exact cst (h3 ((7*s-4-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 7*s-3 ∨ x = 7*s-2 ∨ x = 7*s-1 ∨ x = 7*s ∨ x = 7*s+1 by omega) with e | e | e | e | e
    · exact cst k39 e.symm
    · exact cst k42 e.symm
    · exact cst k23 e.symm
    · exact cst k43 e.symm
    · exact cst k45 e.symm
  · exact cst (h2 ((x-(7*s+2))) (by omega)).2.2 (by omega)
  · rcases (show x = 8*s-2 ∨ x = 8*s-1 ∨ x = 8*s ∨ x = 8*s+1 ∨ x = 8*s+2 by omega) with e | e | e | e | e
    · exact cst k6 e.symm
    · exact cst k46 e.symm
    · exact cst k48 e.symm
    · exact cst k11 e.symm
    · exact cst k40 e.symm
  · exact cst (h0 ((9*s-2-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 9*s-1 ∨ x = 9*s ∨ x = 9*s+1 ∨ x = 9*s+2 ∨ x = 9*s+3 by omega) with e | e | e | e | e
    · exact cst k37 e.symm
    · exact cst k47 e.symm
    · exact cst k41 e.symm
    · exact cst k38 e.symm
    · exact cst k31 e.symm
  · exact cst (h1 ((x-(9*s+4))) (by omega)).2.2 (by omega)
  · rcases (show x = 10*s-1 ∨ x = 10*s ∨ x = 10*s+1 ∨ x = 10*s+2 ∨ x = 10*s+3 ∨ x = 10*s+4 ∨ x = 10*s+5 by omega) with e | e | e | e | e | e | e
    · exact cst k34 e.symm
    · exact cst k1 e.symm
    · exact cst k13 e.symm
    · exact cst k44 e.symm
    · exact cst k4 e.symm
    · exact cst k35 e.symm
    · exact cst (h2 (s-5) (by omega)).2.1 (by omega)
  · rcases (show (12*s-6-x)%2 = 0 ∨ (12*s-6-x)%2 = 1 by omega) with hq | hq
    · exact cst (h1 ((12*s-6-x)/2) (by omega)).2.1 (by omega)
    · exact cst (h2 ((12*s-5-x)/2) (by omega)).2.1 (by omega)
  · rcases (show x = 12*s-5 ∨ x = 12*s-4 ∨ x = 12*s-3 ∨ x = 12*s-2 by omega) with e | e | e | e
    · exact cst (h2 (0) (by omega)).2.1 (by omega)
    · exact cst k32 e.symm
    · exact cst k10 e.symm
    · exact cst k3 e.symm

lemma facts (s : ℕ) (hs : 6 ≤ s) (x : ℕ) (hx : inT (12*s) (6*s-1) (8*s+1) x) : F s x := by
  have key := cov s hs (fun x => inT (12*s) (6*s-1) (8*s+1) x → F s x)
    (fun j hj => ⟨fun _ => (fl0 s hs j hj).1, fun _ => (fl0 s hs j hj).2.1, fun _ => (fl0 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl1 s hs j hj).1, fun _ => (fl1 s hs j hj).2.1, fun _ => (fl1 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl2 s hs j hj).1, fun _ => (fl2 s hs j hj).2.1, fun _ => (fl2 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl3 s hs j hj).1, fun _ => (fl3 s hs j hj).2.1, fun _ => (fl3 s hs j hj).2.2⟩)
    (fun _ => (fc0 s hs).1)
    (fun _ => (fc0 s hs).2.1)
    (fun _ => (fc0 s hs).2.2)
    (fun _ => (fc1 s hs).1)
    (fun _ => (fc1 s hs).2.1)
    (fun _ => (fc1 s hs).2.2)
    (fun _ => (fc2 s hs).1)
    (fun _ => (fc2 s hs).2.1)
    (fun _ => (fc2 s hs).2.2)
    (fun _ => (fc3 s hs).1)
    (fun _ => (fc3 s hs).2.1)
    (fun _ => (fc3 s hs).2.2)
    (fun _ => (fc4 s hs).1)
    (fun _ => (fc4 s hs).2.1)
    (fun _ => (fc4 s hs).2.2)
    (fun _ => (fc5 s hs).1)
    (fun _ => (fc5 s hs).2.1)
    (fun _ => (fc5 s hs).2.2)
    (fun _ => (fc6 s hs).1)
    (fun _ => (fc6 s hs).2.1)
    (fun _ => (fc6 s hs).2.2)
    (fun _ => (fc7 s hs).1)
    (fun _ => (fc7 s hs).2.1)
    (fun _ => (fc7 s hs).2.2)
    (fun _ => (fc8 s hs).1)
    (fun _ => (fc8 s hs).2.1)
    (fun _ => (fc8 s hs).2.2)
    (fun _ => (fc9 s hs).1)
    (fun _ => (fc9 s hs).2.1)
    (fun _ => (fc9 s hs).2.2)
    (fun _ => (fc10 s hs).1)
    (fun _ => (fc10 s hs).2.1)
    (fun _ => (fc10 s hs).2.2)
    (fun _ => (fc11 s hs).1)
    (fun _ => (fc11 s hs).2.1)
    (fun _ => (fc11 s hs).2.2)
    (fun _ => (fc12 s hs).1)
    (fun _ => (fc12 s hs).2.1)
    (fun _ => (fc12 s hs).2.2)
    (fun _ => (fc13 s hs).1)
    (fun _ => (fc13 s hs).2.1)
    (fun _ => (fc13 s hs).2.2)
    (fun _ => (fc14 s hs).1)
    (fun _ => (fc14 s hs).2.1)
    (fun _ => (fc14 s hs).2.2)
    (fun _ => (fc15 s hs).1)
    (fun _ => (fc15 s hs).2.1)
    (fun _ => (fc15 s hs).2.2)
    (fun _ => fs s hs)
    (fun h => absurd h (by unfold inT; omega))
    (fun h => absurd h (by unfold inT; omega))
  exact key x hx.1 hx.2.1 hx

theorem conn (s : ℕ) (hs : 6 ≤ s) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, inT (12*s) (6*s-1) (8*s+1) x → R (12*s - x) (phi s x)) (a1 : R (6*s-1) (12*s - (6*s-1))) (a2 : R (8*s+1) (12*s - (8*s+1))) :
    R (6*s-1) (8*s+1) ∧ ∀ y, 2 ≤ y → y + 2 ≤ 12*s → R (6*s-1) y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0 : ∀ j, j < s-4 → R (12*s-(3*s-3 - 1*j)) (5 + 2*j) ∧ R (12*s-(5 + 2*j)) (9*s-2 - 1*j) ∧ R (12*s-(9*s-2 - 1*j)) (3*s-3 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l0 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e1 : ∀ j, j < s-5 → R (12*s-(3*s+2 + 1*j)) (12*s-6 - 2*j) ∧ R (12*s-(12*s-6 - 2*j)) (9*s+4 + 1*j) ∧ R (12*s-(9*s+4 + 1*j)) (3*s+2 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l1 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e2 : ∀ j, j < s-4 → R (12*s-(5*s+3 + 1*j)) (12*s-5 - 2*j) ∧ R (12*s-(12*s-5 - 2*j)) (7*s+2 + 1*j) ∧ R (12*s-(7*s+2 + 1*j)) (5*s+3 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l2 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e3 : ∀ j, j < s-5 → R (12*s-(5*s-2 - 1*j)) (6 + 2*j) ∧ R (12*s-(6 + 2*j)) (7*s-4 - 1*j) ∧ R (12*s-(7*s-4 - 1*j)) (5*s-2 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l3 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have g00 : ∀ j, j + 1 < s-4 → R (3*s-3 - 1*(j+1)) (3*s-3 - 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s-3 - 1*(j+1)) (3*s+2 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s+2 + 1*(j+0)) (3*s-3 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg00 : ∀ j, j + 1 ≤ s-4 → R (3*s-3 - 1*(0)) (3*s-3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g00 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g01 : ∀ j, j + 0 < s-5 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (7*s+2 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s+2 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (9*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+4 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg01 : ∀ j, j + 0 ≤ s-5 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g01 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g02 : ∀ j, j + 0 < s-5 → R (9*s-2 - 1*(j+0)) (9*s-2 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s-2 - 1*(j+0)) (12*s-6 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s-6 - 2*(j+0)) (7*s-4 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s-4 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s-5 - 2*(j+1)) (9*s-2 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg02 : ∀ j, j + 0 ≤ s-5 → R (9*s-2 - 1*(0)) (9*s-2 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g02 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g10 : ∀ j, j + 1 < s-5 → R (3*s+2 + 1*(j+1)) (3*s+2 + 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s+2 + 1*(j+1)) (3*s-3 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s-3 - 1*(j+1)) (3*s+2 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg10 : ∀ j, j + 1 ≤ s-5 → R (3*s+2 + 1*(0)) (3*s+2 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g10 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g11 : ∀ j, j + 0 < s-6 → R (12*s-6 - 2*(j+0)) (12*s-6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s-6 - 2*(j+0)) (7*s-4 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s-4 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s-5 - 2*(j+1)) (9*s-2 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s-2 - 1*(j+1)) (12*s-6 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg11 : ∀ j, j + 0 ≤ s-6 → R (12*s-6 - 2*(0)) (12*s-6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g11 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g12 : ∀ j, j + 0 < s-6 → R (9*s+4 + 1*(j+0)) (9*s+4 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+4 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (7*s+2 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s+2 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (6 + 2*(j+1)) (9*s+4 + 1*(j+1)) := cst (e1 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg12 : ∀ j, j + 0 ≤ s-6 → R (9*s+4 + 1*(0)) (9*s+4 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g12 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g20 : ∀ j, j + 1 < s-4 → R (5*s+3 + 1*(j+1)) (5*s+3 + 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s+3 + 1*(j+1)) (5*s-2 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s-2 - 1*(j+0)) (5*s+3 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg20 : ∀ j, j + 1 ≤ s-4 → R (5*s+3 + 1*(0)) (5*s+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g20 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g21 : ∀ j, j + 0 < s-5 → R (12*s-5 - 2*(j+0)) (12*s-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s-5 - 2*(j+0)) (9*s-2 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s-2 - 1*(j+0)) (12*s-6 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s-6 - 2*(j+0)) (7*s-4 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s-4 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg21 : ∀ j, j + 0 ≤ s-5 → R (12*s-5 - 2*(0)) (12*s-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g21 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g22 : ∀ j, j + 0 < s-5 → R (7*s+2 + 1*(j+0)) (7*s+2 + 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s+2 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (9*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+4 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (7*s+2 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg22 : ∀ j, j + 0 ≤ s-5 → R (7*s+2 + 1*(0)) (7*s+2 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g22 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g30 : ∀ j, j + 1 < s-5 → R (5*s-2 - 1*(j+1)) (5*s-2 - 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s-2 - 1*(j+1)) (5*s+3 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s+3 + 1*(j+1)) (5*s-2 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg30 : ∀ j, j + 1 ≤ s-5 → R (5*s-2 - 1*(0)) (5*s-2 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g30 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g31 : ∀ j, j + 0 < s-6 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (9*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+4 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (7*s+2 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s+2 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg31 : ∀ j, j + 0 ≤ s-6 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g31 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g32 : ∀ j, j + 0 < s-6 → R (7*s-4 - 1*(j+0)) (7*s-4 - 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s-4 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s-5 - 2*(j+1)) (9*s-2 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s-2 - 1*(j+1)) (12*s-6 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s-6 - 2*(j+1)) (7*s-4 - 1*(j+1)) := cst (e3 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg32 : ∀ j, j + 0 ≤ s-6 → R (7*s-4 - 1*(0)) (7*s-4 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g32 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R (6*s-1) (6*s-1) := hR.refl _
  have n1 : R (6*s-1) (3*s-2) := tr n0 (hR.symm (cst (st (9*s+2) (by unfold inT; omega)) (by omega) (c12 s hs).2.2 : R (3*s-2) (6*s-1)))
  have n2 : R (6*s-1) (6*s+1) := tr n0 (cst a1 (by omega) (by omega) : R (6*s-1) (6*s+1))
  have n3 : R (6*s-1) (7*s-2) := tr n1 (hR.symm (cst (st (5*s+2) (by unfold inT; omega)) (by omega) (c8 s hs).2.2 : R (7*s-2) (3*s-2)))
  have n4 : R (6*s-1) (9*s-1) := tr n2 (cst (st (6*s-1) (by unfold inT; omega)) (by omega) (c12 s hs).1 : R (6*s+1) (9*s-1))
  have n5 : R (6*s-1) (2*s-2) := tr n3 (hR.symm (cst (st (10*s+2) (by unfold inT; omega)) (by omega) (c14 s hs).2.2 : R (2*s-2) (7*s-2)))
  have n6 : R (6*s-1) (9*s+3) := tr n4 (cst (st (3*s+1) (by unfold inT; omega)) (by omega) (c10 s hs).1 : R (9*s-1) (9*s+3))
  have n7 : R (6*s-1) (2*s) := tr n5 (hR.symm (cst (st (10*s) (by unfold inT; omega)) (by omega) (c0 s hs).2.1 : R (2*s) (2*s-2)))
  have n8 : R (6*s-1) (5) := tr n6 (cst (e0 (0) (by omega)).1 (by omega) (by omega) : R (9*s+3) (5))
  have n9 : R (6*s-1) (7*s-1) := tr n7 (hR.symm (cst (st (5*s+1) (by unfold inT; omega)) (by omega) (c6 s hs).2.2 : R (7*s-1) (2*s)))
  have n10 : R (6*s-1) (2*s-5) := tr n8 (cst (Gg01 (s-5) (by omega)) (by omega) (by omega) : R (5) (2*s-5))
  have n11 : R (6*s-1) (7*s+2) := tr n8 (cst (e2 (0) (by omega)).2.1 (by omega) (by omega) : R (5) (7*s+2))
  have n12 : R (6*s-1) (9*s) := tr n9 (hR.symm (cst (st (3*s) (by unfold inT; omega)) (by omega) (c7 s hs).2.1 : R (9*s) (7*s-1)))
  have n13 : R (6*s-1) (10*s-2) := tr n10 (hR.symm (cst (e0 (s-5) (by omega)).1 (by omega) (by omega) : R (10*s-2) (2*s-5)))
  have n14 : R (6*s-1) (8*s-3) := tr n10 (cst (e2 (s-5) (by omega)).2.1 (by omega) (by omega) : R (2*s-5) (8*s-3))
  have n15 : R (6*s-1) (6) := tr n11 (cst (e3 (0) (by omega)).1 (by omega) (by omega) : R (7*s+2) (6))
  have n16 : R (6*s-1) (4*s+1) := tr n12 (hR.symm (cst (st (8*s-1) (by unfold inT; omega)) (by omega) (c15 s hs).2.1 : R (4*s+1) (9*s)))
  have n17 : R (6*s-1) (9*s+4) := tr n13 (hR.symm (cst (Gg12 (s-6) (by omega)) (by omega) (by omega) : R (9*s+4) (10*s-2)))
  have n18 : R (6*s-1) (6*s) := tr n14 (cst (st (4*s+3) (by unfold inT; omega)) (by omega) (c5 s hs).2.1 : R (8*s-3) (6*s))
  have n19 : R (6*s-1) (9*s+1) := tr n16 (hR.symm (cst (st (3*s-1) (by unfold inT; omega)) (by omega) (c9 s hs).1 : R (9*s+1) (4*s+1)))
  have n20 : R (6*s-1) (2*s-3) := tr n18 (cst (st (6*s) (by unfold inT; omega)) (by omega) (c5 s hs).2.2 : R (6*s) (2*s-3))
  have n21 : R (6*s-1) (4*s-2) := tr n19 (hR.symm (cst (st (8*s+2) (by unfold inT; omega)) (by omega) (c13 s hs).2.1 : R (4*s-2) (9*s+1)))
  have n22 : R (6*s-1) (2*s-1) := tr n20 (cst (st (10*s+3) (by unfold inT; omega)) (by omega) (c1 s hs).2.1 : R (2*s-3) (2*s-1))
  have n23 : R (6*s-1) (4*s+2) := tr n21 (hR.symm (cst (st (8*s-2) (by unfold inT; omega)) (by omega) (c2 s hs).1 : R (4*s+2) (4*s-2)))
  have n24 : R (6*s-1) (2*s-4) := tr n22 (cst (st (10*s+1) (by unfold inT; omega)) (by omega) (c4 s hs).2.1 : R (2*s-1) (2*s-4))
  have n25 : R (6*s-1) (4*s-1) := tr n23 (hR.symm (cst (st (8*s+1) (by unfold inT; omega)) (by omega) (c3 s hs).2.2 : R (4*s-1) (4*s+2)))
  have n26 : R (6*s-1) (4*s-3) := tr n24 (cst (st (10*s+4) (by unfold inT; omega)) (by omega) (c11 s hs).2.2 : R (2*s-4) (4*s-3))
  have n27 : R (6*s-1) (8*s+1) := tr n25 (hR.symm (cst a2 (by omega) (by omega) : R (8*s+1) (4*s-1)))
  have n28 : R (6*s-1) (2*s+2) := tr n26 (cst (e0 (s-5) (by omega)).2.2 (by omega) (by omega) : R (4*s-3) (2*s+2))
  have n29 : R (6*s-1) (3) := tr n27 (hR.symm (cst (st (12*s-3) (by unfold inT; omega)) (by omega) (c3 s hs).2.1 : R (3) (8*s+1)))
  have n30 : R (6*s-1) (3*s-3) := tr n28 (hR.symm (cst (Gg00 (s-5) (by omega)) (by omega) (by omega) : R (3*s-3) (2*s+2)))
  have n31 : R (6*s-1) (10*s+4) := tr n29 (hR.symm (cst (st (2*s-4) (by unfold inT; omega)) (by omega) (c4 s hs).2.2 : R (10*s+4) (3)))
  have n32 : R (6*s-1) (3*s+2) := tr n30 (hR.symm (cst (e0 (0) (by omega)).2.2 (by omega) (by omega) : R (3*s+2) (3*s-3)))
  have n33 : R (6*s-1) (12*s-4) := tr n30 (cst (st (9*s+3) (by unfold inT; omega)) (by omega) (c10 s hs).2.1 : R (3*s-3) (12*s-4))
  have n34 : R (6*s-1) (2*s+1) := tr n31 (hR.symm (cst (st (10*s-1) (by unfold inT; omega)) (by omega) (c11 s hs).2.1 : R (2*s+1) (10*s+4)))
  have n35 : R (6*s-1) (8*s-2) := tr n33 (cst (st (4) (by unfold inT; omega)) (by omega) (c2 s hs).2.2 : R (12*s-4) (8*s-2))
  have n36 : R (6*s-1) (5*s+1) := tr n34 (hR.symm (cst (st (7*s-1) (by unfold inT; omega)) (by omega) (c7 s hs).2.2 : R (5*s+1) (2*s+1)))
  have n37 : R (6*s-1) (12*s-3) := tr n35 (cst (st (4*s+2) (by unfold inT; omega)) (by omega) (c3 s hs).1 : R (8*s-2) (12*s-3))
  have n38 : R (6*s-1) (7*s+1) := tr n36 (hR.symm (cst (st (5*s-1) (by unfold inT; omega)) (by omega) (c6 s hs).2.1 : R (7*s+1) (5*s+1)))
  have n39 : R (6*s-1) (10*s+1) := tr n37 (cst (st (3) (by unfold inT; omega)) (by omega) (c4 s hs).1 : R (12*s-3) (10*s+1))
  have n40 : R (6*s-1) (3*s) := tr n38 (hR.symm (cst (st (9*s) (by unfold inT; omega)) (by omega) (c15 s hs).2.2 : R (3*s) (7*s+1)))
  have n41 : R (6*s-1) (12*s-2) := tr n39 (cst (st (2*s-1) (by unfold inT; omega)) (by omega) (c1 s hs).2.2 : R (10*s+1) (12*s-2))
  have n42 : R (6*s-1) (10*s-1) := tr n40 (hR.symm (cst (st (2*s+1) (by unfold inT; omega)) (by omega) (c7 s hs).1 : R (10*s-1) (3*s)))
  have n43 : R (6*s-1) (10*s) := tr n41 (cst (st (2) (by unfold inT; omega)) (by omega) (c0 s hs).1 : R (12*s-2) (10*s))
  have n44 : R (6*s-1) (8*s+3) := tr n42 (hR.symm (cst (st (4*s-3) (by unfold inT; omega)) (by omega) (c11 s hs).1 : R (8*s+3) (10*s-1)))
  have n45 : R (6*s-1) (5*s-1) := tr n43 (cst (st (2*s) (by unfold inT; omega)) (by omega) (c6 s hs).1 : R (10*s) (5*s-1))
  have n46 : R (6*s-1) (9*s-2) := tr n44 (hR.symm (cst (Gg02 (s-5) (by omega)) (by omega) (by omega) : R (9*s-2) (8*s+3)))
  have n47 : R (6*s-1) (8*s-1) := tr n45 (cst (st (7*s+1) (by unfold inT; omega)) (by omega) (c15 s hs).1 : R (5*s-1) (8*s-1))
  have n48 : R (6*s-1) (12*s-6) := tr n46 (cst (e1 (0) (by omega)).1 (by omega) (by omega) : R (9*s-2) (12*s-6))
  have n49 : R (6*s-1) (12*s-5) := tr n46 (hR.symm (cst (e0 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s-5) (9*s-2)))
  have n50 : R (6*s-1) (5*s) := tr n47 (cst (st (4*s+1) (by unfold inT; omega)) (by omega) (c9 s hs).2.1 : R (8*s-1) (5*s))
  have n51 : R (6*s-1) (7*s-4) := tr n48 (cst (e3 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s-6) (7*s-4))
  have n52 : R (6*s-1) (7*s-3) := tr n49 (hR.symm (cst (e2 (0) (by omega)).1 (by omega) (by omega) : R (7*s-3) (12*s-5)))
  have n53 : R (6*s-1) (10*s+2) := tr n50 (cst (st (7*s) (by unfold inT; omega)) (by omega) (c14 s hs).2.1 : R (5*s) (10*s+2))
  have n54 : R (6*s-1) (3*s-1) := tr n52 (hR.symm (cst (st (9*s+1) (by unfold inT; omega)) (by omega) (c13 s hs).2.2 : R (3*s-1) (7*s-3)))
  have n55 : R (6*s-1) (2) := tr n53 (cst (st (2*s-2) (by unfold inT; omega)) (by omega) (c0 s hs).2.2 : R (10*s+2) (2))
  have n56 : R (6*s-1) (7*s) := tr n54 (hR.symm (cst (st (5*s) (by unfold inT; omega)) (by omega) (c9 s hs).2.2 : R (7*s) (3*s-1)))
  have n57 : R (6*s-1) (10*s+3) := tr n55 (cst (st (12*s-2) (by unfold inT; omega)) (by omega) (c1 s hs).1 : R (2) (10*s+3))
  have n58 : R (6*s-1) (5*s+2) := tr n56 (hR.symm (cst (st (7*s-2) (by unfold inT; omega)) (by omega) (c14 s hs).1 : R (5*s+2) (7*s)))
  have n59 : R (6*s-1) (4*s+3) := tr n57 (cst (st (2*s-3) (by unfold inT; omega)) (by omega) (c5 s hs).1 : R (10*s+3) (4*s+3))
  have n60 : R (6*s-1) (8*s) := tr n58 (hR.symm (cst (st (4*s) (by unfold inT; omega)) (by omega) (c8 s hs).2.1 : R (8*s) (5*s+2)))
  have n61 : R (6*s-1) (6*s-2) := tr n59 (cst (e2 (s-5) (by omega)).2.2 (by omega) (by omega) : R (4*s+3) (6*s-2))
  have n62 : R (6*s-1) (4*s) := tr n60 (hR.symm (cst (st (8*s) (by unfold inT; omega)) (by omega) (sg s hs) : R (4*s) (8*s)))
  have n63 : R (6*s-1) (5*s+3) := tr n61 (hR.symm (cst (Gg20 (s-5) (by omega)) (by omega) (by omega) : R (5*s+3) (6*s-2)))
  have n64 : R (6*s-1) (9*s+2) := tr n62 (hR.symm (cst (st (3*s-2) (by unfold inT; omega)) (by omega) (c8 s hs).1 : R (9*s+2) (4*s)))
  have n65 : R (6*s-1) (8*s+2) := tr n63 (cst (st (7*s-3) (by unfold inT; omega)) (by omega) (c13 s hs).1 : R (5*s+3) (8*s+2))
  have n66 : R (6*s-1) (5*s-2) := tr n63 (hR.symm (cst (e2 (0) (by omega)).2.2 (by omega) (by omega) : R (5*s-2) (5*s+3)))
  have n67 : R (6*s-1) (3*s+1) := tr n64 (hR.symm (cst (st (9*s-1) (by unfold inT; omega)) (by omega) (c12 s hs).2.1 : R (3*s+1) (9*s+2)))
  have n68 : R (6*s-1) (4) := tr n65 (cst (st (4*s-2) (by unfold inT; omega)) (by omega) (c2 s hs).2.1 : R (8*s+2) (4))
  refine ⟨n27, ?_⟩
  intro y h2 hy
  have A00 : ∀ j, j < s-4 → R (6*s-1) (3*s-3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n30 (cst (Gg00 (j-0) (by omega)) (by omega) (by omega))
  have A01 : ∀ j, j < s-4 → R (6*s-1) (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n8 (cst (Gg01 (j-0) (by omega)) (by omega) (by omega))
  have A02 : ∀ j, j < s-4 → R (6*s-1) (9*s-2 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n46 (cst (Gg02 (j-0) (by omega)) (by omega) (by omega))
  have A10 : ∀ j, j < s-5 → R (6*s-1) (3*s+2 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n32 (cst (Gg10 (j-0) (by omega)) (by omega) (by omega))
  have A11 : ∀ j, j < s-5 → R (6*s-1) (12*s-6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n48 (cst (Gg11 (j-0) (by omega)) (by omega) (by omega))
  have A12 : ∀ j, j < s-5 → R (6*s-1) (9*s+4 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n17 (cst (Gg12 (j-0) (by omega)) (by omega) (by omega))
  have A20 : ∀ j, j < s-4 → R (6*s-1) (5*s+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n63 (cst (Gg20 (j-0) (by omega)) (by omega) (by omega))
  have A21 : ∀ j, j < s-4 → R (6*s-1) (12*s-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n49 (cst (Gg21 (j-0) (by omega)) (by omega) (by omega))
  have A22 : ∀ j, j < s-4 → R (6*s-1) (7*s+2 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-5) by omega) with e
    · exact tr n11 (cst (Gg22 (j-0) (by omega)) (by omega) (by omega))
  have A30 : ∀ j, j < s-5 → R (6*s-1) (5*s-2 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n66 (cst (Gg30 (j-0) (by omega)) (by omega) (by omega))
  have A31 : ∀ j, j < s-5 → R (6*s-1) (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n15 (cst (Gg31 (j-0) (by omega)) (by omega) (by omega))
  have A32 : ∀ j, j < s-5 → R (6*s-1) (7*s-4 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n51 (cst (Gg32 (j-0) (by omega)) (by omega) (by omega))
  exact cov s hs (fun y => R (6*s-1) y)
    (fun j hj => ⟨A00 j hj, A01 j hj, A02 j hj⟩)
    (fun j hj => ⟨A10 j hj, A11 j hj, A12 j hj⟩)
    (fun j hj => ⟨A20 j hj, A21 j hj, A22 j hj⟩)
    (fun j hj => ⟨A30 j hj, A31 j hj, A32 j hj⟩)
    n55 n43 n5 n41 n57 n22 n35 n21 n68 n23 n37 n27 n29 n39 n24 n20 n59 n18 n7 n45 n36 n34 n40 n9 n1 n62 n58 n54 n16 n50 n67 n6 n33 n26 n42 n31 n0 n4 n64 n52 n65 n19 n3 n56 n53 n38 n47 n12 n60 n2 n25 y h2 hy

theorem pins (s : ℕ) (hs : 6 ≤ s) : Pins (12*s) (6*s-1) (8*s+1) (phi s) (12*s-2) (4*s+2) (10*s) (10*s+1) (2*s) (6*s+2) (6*s-2) (6*s-1) (10*s) (6*s-2) where
  he := by unfold Ad; omega
  hf := by unfold Ad; omega
  Te := by unfold inT; omega
  Tf := by unfold inT; omega
  h1 := (show phi s (12*s-(12*s-2)) = 10*s by rw [show 12*s-(12*s-2) = 2 by omega]; exact (c0 s hs).1)
  h2 := by rw [(c1 s hs).1]; unfold Ad; omega
  h3 := by unfold Ad; omega
  h4 := by rw [(show phi s (12*s-(4*s+2)) = 4*s-2 by rw [show 12*s-(4*s+2) = 8*s-2 by omega]; exact (c2 s hs).1)]; unfold Ad; omega
  h5 := by rw [(c3 s hs).1]; unfold Ad; omega
  h6 := by unfold Ad; omega
  hP := by omega
  hQ := by omega
  hd := by omega
  lt := by omega
  dis := by omega

theorem good (s : ℕ) (hs : 6 ≤ s) (h3 : s % 3 ≠ 1) : Good (12*s) (6*s-1) (8*s+1) (phi s) where
  b1 := by omega
  b2 := by omega
  ne := by omega
  ns := by omega
  c1 := cop_small (6*s-1) (12*s) 2 1 2 (by omega) (by omega) (by omega) (by omega)
  c2 := cop_small (8*s+1) (12*s) 3 2 3 (by omega) (by omega) (by omega) (by omega)
  facts := facts s hs

end P2a

namespace P2b

private def phi (s x : ℕ) : ℕ :=
  if x < 6*s+1 then
   if x < 3*s then
    if x < 2*s-2 then
     if x < 5 then
      if x = 2 then 8*s-2 else
      if x = 3 then 10*s+2 else
      if x = 4 then 3*s-2 else
      x
     else
      if 5 ≤ x ∧ x ≤ 2*s-7 ∧ (x-(5))%2 = 0 then 7*s-3 - 1*((x-(5))/2) else
      if 6 ≤ x ∧ x ≤ 2*s-6 ∧ (x-(6))%2 = 0 then 9*s-3 - 1*((x-(6))/2) else
      if x = 2*s-5 then 3 else
      if x = 2*s-4 then 6*s+2 else
      if x = 2*s-3 then 2*s+2 else
      x
    else
     if x < 2*s+2 then
      if x = 2*s+1 then 6*s+1 else
      if x = 2*s-2 then 3*s+1 else
      if x = 2*s-1 then 10*s+5 else
      if x = 2*s then 3*s else
      x
     else
      if 2*s+3 ≤ x ∧ x ≤ 3*s-3 then 6 + 2*((3*s-3-x)) else
      if x = 3*s-2 then 9*s-2 else
      if x = 2*s+2 then 8*s+1 else
      if x = 3*s-1 then 4*s-1 else
      x
   else
    if x < 4*s+3 then
     if x < 4*s-2 then
      if 3*s+2 ≤ x ∧ x ≤ 4*s-4 then 12*s-5 - 2*((x-(3*s+2))) else
      if x = 3*s+1 then 7*s+1 else
      if x = 3*s then 7*s else
      if x = 4*s-3 then 10*s-1 else
      x
     else
      if x = 4*s then 2 else
      if x = 4*s-2 then 2*s+1 else
      if x = 4*s+2 then 2*s-4 else
      if x = 4*s-1 then 5*s+2 else
      x
    else
     if x < 5*s+1 then
      if 4*s+4 ≤ x ∧ x ≤ 5*s-2 then 5 + 2*((5*s-2-x)) else
      if x = 4*s+3 then 12*s-2 else
      if x = 5*s-1 then 9*s+1 else
      if x = 5*s then 9*s-1 else
      x
     else
      if 5*s+3 ≤ x ∧ x ≤ 6*s-3 then 12*s-6 - 2*((x-(5*s+3))) else
      if x = 6*s then 10*s-2 else
      if x = 5*s+2 then 3*s-1 else
      if x = 5*s+1 then 7*s+2 else
      if x = 6*s-2 then 9*s else
      x
  else
   if x < 9*s then
    if x < 7*s+3 then
     if x < 7*s-1 then
      if 6*s+3 ≤ x ∧ x ≤ 7*s-3 then 5*s-2 - 1*((7*s-3-x)) else
      if x = 6*s+1 then 4*s-2 else
      if x = 6*s+2 then 4*s+2 else
      if x = 7*s-2 then 7*s-1 else
      x
     else
      if x = 7*s+1 then 2*s-2 else
      if x = 7*s then 2*s else
      if x = 7*s+2 then 12*s-3 else
      if x = 7*s-1 then 10*s+3 else
      x
    else
     if x < 8*s+2 then
      if 7*s+3 ≤ x ∧ x ≤ 8*s-3 then 5*s+3 + 1*((x-(7*s+3))) else
      if x = 8*s-1 then 4*s+3 else
      if x = 8*s-2 then 4*s else
      if x = 8*s+1 then 2*s-3 else
      x
     else
      if 8*s+3 ≤ x ∧ x ≤ 9*s-3 then 3*s-3 - 1*((9*s-3-x)) else
      if x = 8*s+2 then 6*s else
      if x = 9*s-2 then 4 else
      if x = 9*s-1 then 10*s+1 else
      x
   else
    if x < 10*s+2 then
     if x < 10*s-2 then
      if 9*s+3 ≤ x ∧ x ≤ 10*s-3 then 3*s+2 + 1*((x-(9*s+3))) else
      if x = 9*s+1 then 10*s else
      if x = 9*s then 9*s+2 else
      if x = 9*s+2 then 6*s-2 else
      x
     else
      if x = 10*s-2 then 8*s+2 else
      if x = 10*s-1 then 10*s+4 else
      if x = 10*s then 5*s-1 else
      if x = 10*s+1 then 5*s else
      x
    else
     if x < 10*s+6 then
      if x = 10*s+2 then 2*s-5 else
      if x = 10*s+5 then 12*s-4 else
      if x = 10*s+4 then 4*s-3 else
      if x = 10*s+3 then 7*s-2 else
      x
     else
      if 10*s+6 ≤ x ∧ x ≤ 12*s-6 ∧ (12*s-6-x)%2 = 0 then 7*s+3 + 1*((12*s-6-x)/2) else
      if 10*s+7 ≤ x ∧ x ≤ 12*s-5 ∧ (12*s-5-x)%2 = 0 then 9*s+3 + 1*((12*s-5-x)/2) else
      if x = 12*s-2 then 8*s-1 else
      if x = 12*s-4 then 2*s-1 else
      if x = 12*s-3 then 5*s+1 else
      x

lemma sg (s : ℕ) (hs : 6 ≤ s) : phi s (8*s) = 8*s := by
  unfold phi
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 4 refine (if_neg (by omega)).trans ?_
  rfl

lemma l0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (5*s-2 - 1*j) = 5 + 2*j ∧ phi s (5 + 2*j) = 7*s-3 - 1*j ∧ phi s (7*s-3 - 1*j) = 5*s-2 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (5*s+3 + 1*j) = 12*s-6 - 2*j ∧ phi s (12*s-6 - 2*j) = 7*s+3 + 1*j ∧ phi s (7*s+3 + 1*j) = 5*s+3 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s+2 + 1*j) = 12*s-5 - 2*j ∧ phi s (12*s-5 - 2*j) = 9*s+3 + 1*j ∧ phi s (9*s+3 + 1*j) = 3*s+2 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s-3 - 1*j) = 6 + 2*j ∧ phi s (6 + 2*j) = 9*s-3 - 1*j ∧ phi s (9*s-3 - 1*j) = 3*s-3 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma c0 (s : ℕ) (hs : 6 ≤ s) :
    phi s (12*s-2) = 8*s-1 ∧ phi s (8*s-1) = 4*s+3 ∧ phi s (4*s+3) = 12*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c1 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2) = 8*s-2 ∧ phi s (8*s-2) = 4*s ∧ phi s (4*s) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c2 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s+2) = 6*s ∧ phi s (6*s) = 10*s-2 ∧ phi s (10*s-2) = 8*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c3 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s-2) = 2*s+1 ∧ phi s (2*s+1) = 6*s+1 ∧ phi s (6*s+1) = 4*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c4 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3) = 10*s+2 ∧ phi s (10*s+2) = 2*s-5 ∧ phi s (2*s-5) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c5 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4) = 3*s-2 ∧ phi s (3*s-2) = 9*s-2 ∧ phi s (9*s-2) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c6 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-4) = 6*s+2 ∧ phi s (6*s+2) = 4*s+2 ∧ phi s (4*s+2) = 2*s-4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c7 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-3) = 2*s+2 ∧ phi s (2*s+2) = 8*s+1 ∧ phi s (8*s+1) = 2*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c8 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-2) = 3*s+1 ∧ phi s (3*s+1) = 7*s+1 ∧ phi s (7*s+1) = 2*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c9 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-1) = 10*s+5 ∧ phi s (10*s+5) = 12*s-4 ∧ phi s (12*s-4) = 2*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c10 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s) = 3*s ∧ phi s (3*s) = 7*s ∧ phi s (7*s) = 2*s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c11 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s-1) = 4*s-1 ∧ phi s (4*s-1) = 5*s+2 ∧ phi s (5*s+2) = 3*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c12 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s-3) = 10*s-1 ∧ phi s (10*s-1) = 10*s+4 ∧ phi s (10*s+4) = 4*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c13 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s-1) = 9*s+1 ∧ phi s (9*s+1) = 10*s ∧ phi s (10*s) = 5*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c14 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s) = 9*s-1 ∧ phi s (9*s-1) = 10*s+1 ∧ phi s (10*s+1) = 5*s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c15 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s+1) = 7*s+2 ∧ phi s (7*s+2) = 12*s-3 ∧ phi s (12*s-3) = 5*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c16 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s-2) = 9*s ∧ phi s (9*s) = 9*s+2 ∧ phi s (9*s+2) = 6*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c17 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s-2) = 7*s-1 ∧ phi s (7*s-1) = 10*s+3 ∧ phi s (10*s+3) = 7*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

private def F (s x : ℕ) : Prop := inT (12*s) (6*s+1) (8*s-1) (phi s x) ∧ phi s (phi s (phi s x)) = x ∧ (x + phi s x + phi s (phi s x)) % (12*s) = 0

lemma cyc {s a b c : ℕ} (h : phi s a = b ∧ phi s b = c ∧ phi s c = a) (ha : inT (12*s) (6*s+1) (8*s-1) a) (hb : inT (12*s) (6*s+1) (8*s-1) b) (hc : inT (12*s) (6*s+1) (8*s-1) c)
    (hsum : a+b+c = 12*s ∨ a+b+c = 2*(12*s)) : F s a ∧ F s b ∧ F s c := by
  obtain ⟨hab, hbc, hca⟩ := h
  have hm : (a+b+c) % (12*s) = 0 := by
    rcases hsum with h | h
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]
  unfold F
  refine ⟨?_, ?_, ?_⟩
  · rw [hab, hbc, hca]; exact ⟨hb, rfl, hm⟩
  · rw [hbc, hca, hab]; refine ⟨hc, rfl, ?_⟩
    rw [show b+c+a = a+b+c by omega]; exact hm
  · rw [hca, hab, hbc]; refine ⟨ha, rfl, ?_⟩
    rw [show c+a+b = a+b+c by omega]; exact hm

lemma fl0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (5*s-2 - 1*j) ∧ F s (5 + 2*j) ∧ F s (7*s-3 - 1*j) :=
  cyc (l0 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (5*s+3 + 1*j) ∧ F s (12*s-6 - 2*j) ∧ F s (7*s+3 + 1*j) :=
  cyc (l1 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s+2 + 1*j) ∧ F s (12*s-5 - 2*j) ∧ F s (9*s+3 + 1*j) :=
  cyc (l2 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s-3 - 1*j) ∧ F s (6 + 2*j) ∧ F s (9*s-3 - 1*j) :=
  cyc (l3 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc0 (s : ℕ) (hs : 6 ≤ s) : F s (12*s-2) ∧ F s (8*s-1) ∧ F s (4*s+3) :=
  cyc (c0 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc1 (s : ℕ) (hs : 6 ≤ s) : F s (2) ∧ F s (8*s-2) ∧ F s (4*s) :=
  cyc (c1 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc2 (s : ℕ) (hs : 6 ≤ s) : F s (8*s+2) ∧ F s (6*s) ∧ F s (10*s-2) :=
  cyc (c2 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc3 (s : ℕ) (hs : 6 ≤ s) : F s (4*s-2) ∧ F s (2*s+1) ∧ F s (6*s+1) :=
  cyc (c3 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc4 (s : ℕ) (hs : 6 ≤ s) : F s (3) ∧ F s (10*s+2) ∧ F s (2*s-5) :=
  cyc (c4 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc5 (s : ℕ) (hs : 6 ≤ s) : F s (4) ∧ F s (3*s-2) ∧ F s (9*s-2) :=
  cyc (c5 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc6 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-4) ∧ F s (6*s+2) ∧ F s (4*s+2) :=
  cyc (c6 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc7 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-3) ∧ F s (2*s+2) ∧ F s (8*s+1) :=
  cyc (c7 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc8 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-2) ∧ F s (3*s+1) ∧ F s (7*s+1) :=
  cyc (c8 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc9 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-1) ∧ F s (10*s+5) ∧ F s (12*s-4) :=
  cyc (c9 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc10 (s : ℕ) (hs : 6 ≤ s) : F s (2*s) ∧ F s (3*s) ∧ F s (7*s) :=
  cyc (c10 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc11 (s : ℕ) (hs : 6 ≤ s) : F s (3*s-1) ∧ F s (4*s-1) ∧ F s (5*s+2) :=
  cyc (c11 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc12 (s : ℕ) (hs : 6 ≤ s) : F s (4*s-3) ∧ F s (10*s-1) ∧ F s (10*s+4) :=
  cyc (c12 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc13 (s : ℕ) (hs : 6 ≤ s) : F s (5*s-1) ∧ F s (9*s+1) ∧ F s (10*s) :=
  cyc (c13 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc14 (s : ℕ) (hs : 6 ≤ s) : F s (5*s) ∧ F s (9*s-1) ∧ F s (10*s+1) :=
  cyc (c14 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc15 (s : ℕ) (hs : 6 ≤ s) : F s (5*s+1) ∧ F s (7*s+2) ∧ F s (12*s-3) :=
  cyc (c15 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc16 (s : ℕ) (hs : 6 ≤ s) : F s (6*s-2) ∧ F s (9*s) ∧ F s (9*s+2) :=
  cyc (c16 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc17 (s : ℕ) (hs : 6 ≤ s) : F s (7*s-2) ∧ F s (7*s-1) ∧ F s (10*s+3) :=
  cyc (c17 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fs (s : ℕ) (hs : 6 ≤ s) : F s (8*s) := by
  unfold F
  rw [sg s hs, sg s hs, sg s hs]
  refine ⟨(by unfold inT; omega), rfl, ?_⟩
  rw [show 8*s + (8*s) + (8*s) = 2*(12*s) by omega, Nat.mul_mod_left]

/-- Every label lies on a ladder or in the core. -/
lemma cov (s : ℕ) (hs : 6 ≤ s) (P : ℕ → Prop)
    (h0 : ∀ j, j < s-5 → P (5*s-2 - 1*j) ∧ P (5 + 2*j) ∧ P (7*s-3 - 1*j))
    (h1 : ∀ j, j < s-5 → P (5*s+3 + 1*j) ∧ P (12*s-6 - 2*j) ∧ P (7*s+3 + 1*j))
    (h2 : ∀ j, j < s-5 → P (3*s+2 + 1*j) ∧ P (12*s-5 - 2*j) ∧ P (9*s+3 + 1*j))
    (h3 : ∀ j, j < s-5 → P (3*s-3 - 1*j) ∧ P (6 + 2*j) ∧ P (9*s-3 - 1*j))
    (k0 : P (12*s-2)) (k1 : P (8*s-1)) (k2 : P (4*s+3)) (k3 : P (2)) (k4 : P (8*s-2)) (k5 : P (4*s)) (k6 : P (8*s+2)) (k7 : P (6*s)) (k8 : P (10*s-2)) (k9 : P (4*s-2)) (k10 : P (2*s+1)) (k11 : P (6*s+1)) (k12 : P (3)) (k13 : P (10*s+2)) (k14 : P (2*s-5)) (k15 : P (4)) (k16 : P (3*s-2)) (k17 : P (9*s-2)) (k18 : P (2*s-4)) (k19 : P (6*s+2)) (k20 : P (4*s+2)) (k21 : P (2*s-3)) (k22 : P (2*s+2)) (k23 : P (8*s+1)) (k24 : P (2*s-2)) (k25 : P (3*s+1)) (k26 : P (7*s+1)) (k27 : P (2*s-1)) (k28 : P (10*s+5)) (k29 : P (12*s-4)) (k30 : P (2*s)) (k31 : P (3*s)) (k32 : P (7*s)) (k33 : P (3*s-1)) (k34 : P (4*s-1)) (k35 : P (5*s+2)) (k36 : P (4*s-3)) (k37 : P (10*s-1)) (k38 : P (10*s+4)) (k39 : P (5*s-1)) (k40 : P (9*s+1)) (k41 : P (10*s)) (k42 : P (5*s)) (k43 : P (9*s-1)) (k44 : P (10*s+1)) (k45 : P (5*s+1)) (k46 : P (7*s+2)) (k47 : P (12*s-3)) (k48 : P (6*s-2)) (k49 : P (9*s)) (k50 : P (9*s+2)) (k51 : P (7*s-2)) (k52 : P (7*s-1)) (k53 : P (10*s+3)) (k54 : P (8*s)) (k55 : P (6*s-1)) (k56 : P (4*s+1))
    (x : ℕ) (hlo : 2 ≤ x) (hx : x + 2 ≤ 12*s) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 2*s-6) ∨ (2*s-6 ≤ x ∧ x < 2*s+3) ∨ (2*s+3 ≤ x ∧ x < 3*s-2) ∨ (3*s-2 ≤ x ∧ x < 3*s+2) ∨ (3*s+2 ≤ x ∧ x < 4*s-3) ∨ (4*s-3 ≤ x ∧ x < 4*s+4) ∨ (4*s+4 ≤ x ∧ x < 5*s-1) ∨ (5*s-1 ≤ x ∧ x < 5*s+3) ∨ (5*s+3 ≤ x ∧ x < 6*s-2) ∨ (6*s-2 ≤ x ∧ x < 6*s+3) ∨ (6*s+3 ≤ x ∧ x < 7*s-2) ∨ (7*s-2 ≤ x ∧ x < 7*s+3) ∨ (7*s+3 ≤ x ∧ x < 8*s-2) ∨ (8*s-2 ≤ x ∧ x < 8*s+3) ∨ (8*s+3 ≤ x ∧ x < 9*s-2) ∨ (9*s-2 ≤ x ∧ x < 9*s+3) ∨ (9*s+3 ≤ x ∧ x < 10*s-2) ∨ (10*s-2 ≤ x ∧ x < 10*s+7) ∨ (10*s+7 ≤ x ∧ x < 12*s-5) ∨ (12*s-5 ≤ x ∧ x < 12*s-1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
    · exact cst k3 e.symm
    · exact cst k12 e.symm
    · exact cst k15 e.symm
    · exact cst (h0 (0) (by omega)).2.1 (by omega)
  · rcases (show (x-(5))%2 = 0 ∨ (x-(5))%2 = 1 by omega) with hq | hq
    · exact cst (h0 ((x-(5))/2) (by omega)).2.1 (by omega)
    · exact cst (h3 ((x-(6))/2) (by omega)).2.1 (by omega)
  · rcases (show x = 2*s-6 ∨ x = 2*s-5 ∨ x = 2*s-4 ∨ x = 2*s-3 ∨ x = 2*s-2 ∨ x = 2*s-1 ∨ x = 2*s ∨ x = 2*s+1 ∨ x = 2*s+2 by omega) with e | e | e | e | e | e | e | e | e
    · exact cst (h3 (s-6) (by omega)).2.1 (by omega)
    · exact cst k14 e.symm
    · exact cst k18 e.symm
    · exact cst k21 e.symm
    · exact cst k24 e.symm
    · exact cst k27 e.symm
    · exact cst k30 e.symm
    · exact cst k10 e.symm
    · exact cst k22 e.symm
  · exact cst (h3 ((3*s-3-x)) (by omega)).1 (by omega)
  · rcases (show x = 3*s-2 ∨ x = 3*s-1 ∨ x = 3*s ∨ x = 3*s+1 by omega) with e | e | e | e
    · exact cst k16 e.symm
    · exact cst k33 e.symm
    · exact cst k31 e.symm
    · exact cst k25 e.symm
  · exact cst (h2 ((x-(3*s+2))) (by omega)).1 (by omega)
  · rcases (show x = 4*s-3 ∨ x = 4*s-2 ∨ x = 4*s-1 ∨ x = 4*s ∨ x = 4*s+1 ∨ x = 4*s+2 ∨ x = 4*s+3 by omega) with e | e | e | e | e | e | e
    · exact cst k36 e.symm
    · exact cst k9 e.symm
    · exact cst k34 e.symm
    · exact cst k5 e.symm
    · exact cst k56 e.symm
    · exact cst k20 e.symm
    · exact cst k2 e.symm
  · exact cst (h0 ((5*s-2-x)) (by omega)).1 (by omega)
  · rcases (show x = 5*s-1 ∨ x = 5*s ∨ x = 5*s+1 ∨ x = 5*s+2 by omega) with e | e | e | e
    · exact cst k39 e.symm
    · exact cst k42 e.symm
    · exact cst k45 e.symm
    · exact cst k35 e.symm
  · exact cst (h1 ((x-(5*s+3))) (by omega)).1 (by omega)
  · rcases (show x = 6*s-2 ∨ x = 6*s-1 ∨ x = 6*s ∨ x = 6*s+1 ∨ x = 6*s+2 by omega) with e | e | e | e | e
    · exact cst k48 e.symm
    · exact cst k55 e.symm
    · exact cst k7 e.symm
    · exact cst k11 e.symm
    · exact cst k19 e.symm
  · exact cst (h0 ((7*s-3-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 7*s-2 ∨ x = 7*s-1 ∨ x = 7*s ∨ x = 7*s+1 ∨ x = 7*s+2 by omega) with e | e | e | e | e
    · exact cst k51 e.symm
    · exact cst k52 e.symm
    · exact cst k32 e.symm
    · exact cst k26 e.symm
    · exact cst k46 e.symm
  · exact cst (h1 ((x-(7*s+3))) (by omega)).2.2 (by omega)
  · rcases (show x = 8*s-2 ∨ x = 8*s-1 ∨ x = 8*s ∨ x = 8*s+1 ∨ x = 8*s+2 by omega) with e | e | e | e | e
    · exact cst k4 e.symm
    · exact cst k1 e.symm
    · exact cst k54 e.symm
    · exact cst k23 e.symm
    · exact cst k6 e.symm
  · exact cst (h3 ((9*s-3-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 9*s-2 ∨ x = 9*s-1 ∨ x = 9*s ∨ x = 9*s+1 ∨ x = 9*s+2 by omega) with e | e | e | e | e
    · exact cst k17 e.symm
    · exact cst k43 e.symm
    · exact cst k49 e.symm
    · exact cst k40 e.symm
    · exact cst k50 e.symm
  · exact cst (h2 ((x-(9*s+3))) (by omega)).2.2 (by omega)
  · rcases (show x = 10*s-2 ∨ x = 10*s-1 ∨ x = 10*s ∨ x = 10*s+1 ∨ x = 10*s+2 ∨ x = 10*s+3 ∨ x = 10*s+4 ∨ x = 10*s+5 ∨ x = 10*s+6 by omega) with e | e | e | e | e | e | e | e | e
    · exact cst k8 e.symm
    · exact cst k37 e.symm
    · exact cst k41 e.symm
    · exact cst k44 e.symm
    · exact cst k13 e.symm
    · exact cst k53 e.symm
    · exact cst k38 e.symm
    · exact cst k28 e.symm
    · exact cst (h1 (s-6) (by omega)).2.1 (by omega)
  · rcases (show (12*s-6-x)%2 = 0 ∨ (12*s-6-x)%2 = 1 by omega) with hq | hq
    · exact cst (h1 ((12*s-6-x)/2) (by omega)).2.1 (by omega)
    · exact cst (h2 ((12*s-5-x)/2) (by omega)).2.1 (by omega)
  · rcases (show x = 12*s-5 ∨ x = 12*s-4 ∨ x = 12*s-3 ∨ x = 12*s-2 by omega) with e | e | e | e
    · exact cst (h2 (0) (by omega)).2.1 (by omega)
    · exact cst k29 e.symm
    · exact cst k47 e.symm
    · exact cst k0 e.symm

lemma facts (s : ℕ) (hs : 6 ≤ s) (x : ℕ) (hx : inT (12*s) (6*s+1) (8*s-1) x) : F s x := by
  have key := cov s hs (fun x => inT (12*s) (6*s+1) (8*s-1) x → F s x)
    (fun j hj => ⟨fun _ => (fl0 s hs j hj).1, fun _ => (fl0 s hs j hj).2.1, fun _ => (fl0 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl1 s hs j hj).1, fun _ => (fl1 s hs j hj).2.1, fun _ => (fl1 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl2 s hs j hj).1, fun _ => (fl2 s hs j hj).2.1, fun _ => (fl2 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl3 s hs j hj).1, fun _ => (fl3 s hs j hj).2.1, fun _ => (fl3 s hs j hj).2.2⟩)
    (fun _ => (fc0 s hs).1)
    (fun _ => (fc0 s hs).2.1)
    (fun _ => (fc0 s hs).2.2)
    (fun _ => (fc1 s hs).1)
    (fun _ => (fc1 s hs).2.1)
    (fun _ => (fc1 s hs).2.2)
    (fun _ => (fc2 s hs).1)
    (fun _ => (fc2 s hs).2.1)
    (fun _ => (fc2 s hs).2.2)
    (fun _ => (fc3 s hs).1)
    (fun _ => (fc3 s hs).2.1)
    (fun _ => (fc3 s hs).2.2)
    (fun _ => (fc4 s hs).1)
    (fun _ => (fc4 s hs).2.1)
    (fun _ => (fc4 s hs).2.2)
    (fun _ => (fc5 s hs).1)
    (fun _ => (fc5 s hs).2.1)
    (fun _ => (fc5 s hs).2.2)
    (fun _ => (fc6 s hs).1)
    (fun _ => (fc6 s hs).2.1)
    (fun _ => (fc6 s hs).2.2)
    (fun _ => (fc7 s hs).1)
    (fun _ => (fc7 s hs).2.1)
    (fun _ => (fc7 s hs).2.2)
    (fun _ => (fc8 s hs).1)
    (fun _ => (fc8 s hs).2.1)
    (fun _ => (fc8 s hs).2.2)
    (fun _ => (fc9 s hs).1)
    (fun _ => (fc9 s hs).2.1)
    (fun _ => (fc9 s hs).2.2)
    (fun _ => (fc10 s hs).1)
    (fun _ => (fc10 s hs).2.1)
    (fun _ => (fc10 s hs).2.2)
    (fun _ => (fc11 s hs).1)
    (fun _ => (fc11 s hs).2.1)
    (fun _ => (fc11 s hs).2.2)
    (fun _ => (fc12 s hs).1)
    (fun _ => (fc12 s hs).2.1)
    (fun _ => (fc12 s hs).2.2)
    (fun _ => (fc13 s hs).1)
    (fun _ => (fc13 s hs).2.1)
    (fun _ => (fc13 s hs).2.2)
    (fun _ => (fc14 s hs).1)
    (fun _ => (fc14 s hs).2.1)
    (fun _ => (fc14 s hs).2.2)
    (fun _ => (fc15 s hs).1)
    (fun _ => (fc15 s hs).2.1)
    (fun _ => (fc15 s hs).2.2)
    (fun _ => (fc16 s hs).1)
    (fun _ => (fc16 s hs).2.1)
    (fun _ => (fc16 s hs).2.2)
    (fun _ => (fc17 s hs).1)
    (fun _ => (fc17 s hs).2.1)
    (fun _ => (fc17 s hs).2.2)
    (fun _ => fs s hs)
    (fun h => absurd h (by unfold inT; omega))
    (fun h => absurd h (by unfold inT; omega))
  exact key x hx.1 hx.2.1 hx

theorem conn (s : ℕ) (hs : 6 ≤ s) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, inT (12*s) (6*s+1) (8*s-1) x → R (12*s - x) (phi s x)) (a1 : R (6*s+1) (12*s - (6*s+1))) (a2 : R (8*s-1) (12*s - (8*s-1))) :
    R (6*s+1) (8*s-1) ∧ ∀ y, 2 ≤ y → y + 2 ≤ 12*s → R (6*s+1) y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0 : ∀ j, j < s-5 → R (12*s-(5*s-2 - 1*j)) (5 + 2*j) ∧ R (12*s-(5 + 2*j)) (7*s-3 - 1*j) ∧ R (12*s-(7*s-3 - 1*j)) (5*s-2 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l0 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e1 : ∀ j, j < s-5 → R (12*s-(5*s+3 + 1*j)) (12*s-6 - 2*j) ∧ R (12*s-(12*s-6 - 2*j)) (7*s+3 + 1*j) ∧ R (12*s-(7*s+3 + 1*j)) (5*s+3 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l1 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e2 : ∀ j, j < s-5 → R (12*s-(3*s+2 + 1*j)) (12*s-5 - 2*j) ∧ R (12*s-(12*s-5 - 2*j)) (9*s+3 + 1*j) ∧ R (12*s-(9*s+3 + 1*j)) (3*s+2 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l2 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e3 : ∀ j, j < s-5 → R (12*s-(3*s-3 - 1*j)) (6 + 2*j) ∧ R (12*s-(6 + 2*j)) (9*s-3 - 1*j) ∧ R (12*s-(9*s-3 - 1*j)) (3*s-3 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l3 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have g00 : ∀ j, j + 1 < s-5 → R (5*s-2 - 1*(j+1)) (5*s-2 - 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s-2 - 1*(j+1)) (5*s+3 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s+3 + 1*(j+0)) (5*s-2 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg00 : ∀ j, j + 1 ≤ s-5 → R (5*s-2 - 1*(0)) (5*s-2 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g00 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g01 : ∀ j, j + 0 < s-6 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (9*s+3 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+3 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (7*s+3 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s+3 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg01 : ∀ j, j + 0 ≤ s-6 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g01 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g02 : ∀ j, j + 0 < s-6 → R (7*s-3 - 1*(j+0)) (7*s-3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s-3 - 1*(j+0)) (12*s-6 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s-6 - 2*(j+0)) (9*s-3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s-3 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s-5 - 2*(j+1)) (7*s-3 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg02 : ∀ j, j + 0 ≤ s-6 → R (7*s-3 - 1*(0)) (7*s-3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g02 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g10 : ∀ j, j + 1 < s-5 → R (5*s+3 + 1*(j+1)) (5*s+3 + 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s+3 + 1*(j+1)) (5*s-2 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s-2 - 1*(j+1)) (5*s+3 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg10 : ∀ j, j + 1 ≤ s-5 → R (5*s+3 + 1*(0)) (5*s+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g10 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g11 : ∀ j, j + 0 < s-6 → R (12*s-6 - 2*(j+0)) (12*s-6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s-6 - 2*(j+0)) (9*s-3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s-3 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s-5 - 2*(j+1)) (7*s-3 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s-3 - 1*(j+1)) (12*s-6 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg11 : ∀ j, j + 0 ≤ s-6 → R (12*s-6 - 2*(0)) (12*s-6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g11 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g12 : ∀ j, j + 0 < s-6 → R (7*s+3 + 1*(j+0)) (7*s+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s+3 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (9*s+3 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+3 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (6 + 2*(j+1)) (7*s+3 + 1*(j+1)) := cst (e1 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg12 : ∀ j, j + 0 ≤ s-6 → R (7*s+3 + 1*(0)) (7*s+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g12 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g20 : ∀ j, j + 1 < s-5 → R (3*s+2 + 1*(j+1)) (3*s+2 + 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s+2 + 1*(j+1)) (3*s-3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s-3 - 1*(j+0)) (3*s+2 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg20 : ∀ j, j + 1 ≤ s-5 → R (3*s+2 + 1*(0)) (3*s+2 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g20 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g21 : ∀ j, j + 0 < s-6 → R (12*s-5 - 2*(j+0)) (12*s-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s-5 - 2*(j+0)) (7*s-3 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s-3 - 1*(j+0)) (12*s-6 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s-6 - 2*(j+0)) (9*s-3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s-3 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg21 : ∀ j, j + 0 ≤ s-6 → R (12*s-5 - 2*(0)) (12*s-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g21 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g22 : ∀ j, j + 0 < s-6 → R (9*s+3 + 1*(j+0)) (9*s+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+3 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (7*s+3 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s+3 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (9*s+3 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg22 : ∀ j, j + 0 ≤ s-6 → R (9*s+3 + 1*(0)) (9*s+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g22 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g30 : ∀ j, j + 1 < s-5 → R (3*s-3 - 1*(j+1)) (3*s-3 - 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s-3 - 1*(j+1)) (3*s+2 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s+2 + 1*(j+1)) (3*s-3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg30 : ∀ j, j + 1 ≤ s-5 → R (3*s-3 - 1*(0)) (3*s-3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g30 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g31 : ∀ j, j + 0 < s-6 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (7*s+3 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s+3 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (9*s+3 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+3 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg31 : ∀ j, j + 0 ≤ s-6 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g31 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g32 : ∀ j, j + 0 < s-6 → R (9*s-3 - 1*(j+0)) (9*s-3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s-3 - 1*(j+0)) (12*s-5 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s-5 - 2*(j+1)) (7*s-3 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s-3 - 1*(j+1)) (12*s-6 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s-6 - 2*(j+1)) (9*s-3 - 1*(j+1)) := cst (e3 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg32 : ∀ j, j + 0 ≤ s-6 → R (9*s-3 - 1*(0)) (9*s-3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g32 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R (6*s+1) (6*s+1) := hR.refl _
  have n1 : R (6*s+1) (10*s-1) := tr n0 (hR.symm (cst (st (2*s+1) (by unfold inT; omega)) (by omega) (c3 s hs).2.1 : R (10*s-1) (6*s+1)))
  have n2 : R (6*s+1) (6*s-1) := tr n0 (cst a1 (by omega) (by omega) : R (6*s+1) (6*s-1))
  have n3 : R (6*s+1) (8*s+3) := tr n1 (hR.symm (cst (st (4*s-3) (by unfold inT; omega)) (by omega) (c12 s hs).1 : R (8*s+3) (10*s-1)))
  have n4 : R (6*s+1) (4*s-2) := tr n2 (cst (st (6*s+1) (by unfold inT; omega)) (by omega) (c3 s hs).2.2 : R (6*s-1) (4*s-2))
  have n5 : R (6*s+1) (9*s-3) := tr n3 (hR.symm (cst (Gg32 (s-6) (by omega)) (by omega) (by omega) : R (9*s-3) (8*s+3)))
  have n6 : R (6*s+1) (6*s) := tr n4 (cst (st (8*s+2) (by unfold inT; omega)) (by omega) (c2 s hs).1 : R (4*s-2) (6*s))
  have n7 : R (6*s+1) (12*s-6) := tr n5 (hR.symm (cst (e3 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s-6) (9*s-3)))
  have n8 : R (6*s+1) (10*s-2) := tr n6 (cst (st (6*s) (by unfold inT; omega)) (by omega) (c2 s hs).2.1 : R (6*s) (10*s-2))
  have n9 : R (6*s+1) (7*s-3) := tr n7 (hR.symm (cst (e1 (0) (by omega)).1 (by omega) (by omega) : R (7*s-3) (12*s-6)))
  have n10 : R (6*s+1) (8*s+1) := tr n8 (cst (st (2*s+2) (by unfold inT; omega)) (by omega) (c7 s hs).2.1 : R (10*s-2) (8*s+1))
  have n11 : R (6*s+1) (12*s-5) := tr n9 (hR.symm (cst (e0 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s-5) (7*s-3)))
  have n12 : R (6*s+1) (5*s+2) := tr n10 (cst (st (4*s-1) (by unfold inT; omega)) (by omega) (c11 s hs).2.1 : R (8*s+1) (5*s+2))
  have n13 : R (6*s+1) (9*s-2) := tr n11 (hR.symm (cst (e2 (0) (by omega)).1 (by omega) (by omega) : R (9*s-2) (12*s-5)))
  have n14 : R (6*s+1) (7*s-1) := tr n12 (cst (st (7*s-2) (by unfold inT; omega)) (by omega) (c17 s hs).1 : R (5*s+2) (7*s-1))
  have n15 : R (6*s+1) (9*s+2) := tr n13 (hR.symm (cst (st (3*s-2) (by unfold inT; omega)) (by omega) (c5 s hs).2.1 : R (9*s+2) (9*s-2)))
  have n16 : R (6*s+1) (7*s+2) := tr n14 (cst (st (5*s+1) (by unfold inT; omega)) (by omega) (c15 s hs).1 : R (7*s-1) (7*s+2))
  have n17 : R (6*s+1) (3*s) := tr n15 (hR.symm (cst (st (9*s) (by unfold inT; omega)) (by omega) (c16 s hs).2.1 : R (3*s) (9*s+2)))
  have n18 : R (6*s+1) (5) := tr n16 (cst (e0 (0) (by omega)).1 (by omega) (by omega) : R (7*s+2) (5))
  have n19 : R (6*s+1) (10*s) := tr n17 (hR.symm (cst (st (2*s) (by unfold inT; omega)) (by omega) (c10 s hs).1 : R (10*s) (3*s)))
  have n20 : R (6*s+1) (2*s-7) := tr n18 (cst (Gg01 (s-6) (by omega)) (by omega) (by omega) : R (5) (2*s-7))
  have n21 : R (6*s+1) (9*s+3) := tr n18 (cst (e2 (0) (by omega)).2.1 (by omega) (by omega) : R (5) (9*s+3))
  have n22 : R (6*s+1) (3*s-1) := tr n19 (hR.symm (cst (st (9*s+1) (by unfold inT; omega)) (by omega) (c13 s hs).2.1 : R (3*s-1) (10*s)))
  have n23 : R (6*s+1) (10*s-3) := tr n20 (cst (e2 (s-6) (by omega)).2.1 (by omega) (by omega) : R (2*s-7) (10*s-3))
  have n24 : R (6*s+1) (6) := tr n21 (cst (e3 (0) (by omega)).1 (by omega) (by omega) : R (9*s+3) (6))
  have n25 : R (6*s+1) (7*s-2) := tr n22 (hR.symm (cst (st (5*s+2) (by unfold inT; omega)) (by omega) (c11 s hs).2.2 : R (7*s-2) (3*s-1)))
  have n26 : R (6*s+1) (2*s-6) := tr n23 (cst (e3 (s-6) (by omega)).1 (by omega) (by omega) : R (10*s-3) (2*s-6))
  have n27 : R (6*s+1) (7*s+3) := tr n24 (cst (e1 (0) (by omega)).2.1 (by omega) (by omega) : R (6) (7*s+3))
  have n28 : R (6*s+1) (2*s-3) := tr n25 (hR.symm (cst (st (10*s+3) (by unfold inT; omega)) (by omega) (c17 s hs).2.2 : R (2*s-3) (7*s-2)))
  have n29 : R (6*s+1) (8*s-3) := tr n26 (cst (e1 (s-6) (by omega)).2.1 (by omega) (by omega) : R (2*s-6) (8*s-3))
  have n30 : R (6*s+1) (4*s-1) := tr n28 (hR.symm (cst (st (8*s+1) (by unfold inT; omega)) (by omega) (c7 s hs).2.2 : R (4*s-1) (2*s-3)))
  have n31 : R (6*s+1) (12*s-2) := tr n29 (cst (st (4*s+3) (by unfold inT; omega)) (by omega) (c0 s hs).2.2 : R (8*s-3) (12*s-2))
  have n32 : R (6*s+1) (9*s+1) := tr n30 (hR.symm (cst (st (3*s-1) (by unfold inT; omega)) (by omega) (c11 s hs).1 : R (9*s+1) (4*s-1)))
  have n33 : R (6*s+1) (8*s-2) := tr n31 (cst (st (2) (by unfold inT; omega)) (by omega) (c1 s hs).1 : R (12*s-2) (8*s-2))
  have n34 : R (6*s+1) (7*s+1) := tr n32 (hR.symm (cst (st (5*s-1) (by unfold inT; omega)) (by omega) (c13 s hs).1 : R (7*s+1) (9*s+1)))
  have n35 : R (6*s+1) (2*s-4) := tr n33 (cst (st (4*s+2) (by unfold inT; omega)) (by omega) (c6 s hs).2.2 : R (8*s-2) (2*s-4))
  have n36 : R (6*s+1) (9*s-1) := tr n34 (hR.symm (cst (st (3*s+1) (by unfold inT; omega)) (by omega) (c8 s hs).2.1 : R (9*s-1) (7*s+1)))
  have n37 : R (6*s+1) (4*s-3) := tr n35 (cst (st (10*s+4) (by unfold inT; omega)) (by omega) (c12 s hs).2.2 : R (2*s-4) (4*s-3))
  have n38 : R (6*s+1) (7*s) := tr n36 (hR.symm (cst (st (5*s) (by unfold inT; omega)) (by omega) (c14 s hs).1 : R (7*s) (9*s-1)))
  have n39 : R (6*s+1) (2*s+3) := tr n37 (cst (e3 (s-6) (by omega)).2.2 (by omega) (by omega) : R (4*s-3) (2*s+3))
  have n40 : R (6*s+1) (9*s) := tr n38 (hR.symm (cst (st (3*s) (by unfold inT; omega)) (by omega) (c10 s hs).2.1 : R (9*s) (7*s)))
  have n41 : R (6*s+1) (3*s-3) := tr n39 (hR.symm (cst (Gg30 (s-6) (by omega)) (by omega) (by omega) : R (3*s-3) (2*s+3)))
  have n42 : R (6*s+1) (6*s+2) := tr n40 (hR.symm (cst (st (6*s-2) (by unfold inT; omega)) (by omega) (c16 s hs).1 : R (6*s+2) (9*s)))
  have n43 : R (6*s+1) (3*s+2) := tr n41 (cst (e2 (0) (by omega)).2.2 (by omega) (by omega) : R (3*s-3) (3*s+2))
  have n44 : R (6*s+1) (10*s+4) := tr n42 (hR.symm (cst (st (2*s-4) (by unfold inT; omega)) (by omega) (c6 s hs).1 : R (10*s+4) (6*s+2)))
  have n45 : R (6*s+1) (4) := tr n43 (cst (st (9*s-2) (by unfold inT; omega)) (by omega) (c5 s hs).2.2 : R (3*s+2) (4))
  have n46 : R (6*s+1) (2*s+1) := tr n44 (hR.symm (cst (st (10*s-1) (by unfold inT; omega)) (by omega) (c12 s hs).2.1 : R (2*s+1) (10*s+4)))
  have n47 : R (6*s+1) (2*s-1) := tr n45 (cst (st (12*s-4) (by unfold inT; omega)) (by omega) (c9 s hs).2.2 : R (4) (2*s-1))
  have n48 : R (6*s+1) (8*s+2) := tr n46 (hR.symm (cst (st (4*s-2) (by unfold inT; omega)) (by omega) (c3 s hs).1 : R (8*s+2) (2*s+1)))
  have n49 : R (6*s+1) (5*s) := tr n47 (cst (st (10*s+1) (by unfold inT; omega)) (by omega) (c14 s hs).2.2 : R (2*s-1) (5*s))
  have n50 : R (6*s+1) (2*s+2) := tr n48 (hR.symm (cst (st (10*s-2) (by unfold inT; omega)) (by omega) (c2 s hs).2.2 : R (2*s+2) (8*s+2)))
  have n51 : R (6*s+1) (2*s) := tr n49 (cst (st (7*s) (by unfold inT; omega)) (by omega) (c10 s hs).2.2 : R (5*s) (2*s))
  have n52 : R (6*s+1) (10*s+3) := tr n50 (hR.symm (cst (st (2*s-3) (by unfold inT; omega)) (by omega) (c7 s hs).1 : R (10*s+3) (2*s+2)))
  have n53 : R (6*s+1) (5*s-1) := tr n51 (cst (st (10*s) (by unfold inT; omega)) (by omega) (c13 s hs).2.2 : R (2*s) (5*s-1))
  have n54 : R (6*s+1) (5*s+1) := tr n52 (hR.symm (cst (st (7*s-1) (by unfold inT; omega)) (by omega) (c17 s hs).2.1 : R (5*s+1) (10*s+3)))
  have n55 : R (6*s+1) (2*s-2) := tr n53 (cst (st (7*s+1) (by unfold inT; omega)) (by omega) (c8 s hs).2.2 : R (5*s-1) (2*s-2))
  have n56 : R (6*s+1) (3) := tr n54 (hR.symm (cst (st (12*s-3) (by unfold inT; omega)) (by omega) (c15 s hs).2.2 : R (3) (5*s+1)))
  have n57 : R (6*s+1) (2*s-5) := tr n55 (cst (st (10*s+2) (by unfold inT; omega)) (by omega) (c4 s hs).2.1 : R (2*s-2) (2*s-5))
  have n58 : R (6*s+1) (10*s+5) := tr n56 (hR.symm (cst (st (2*s-5) (by unfold inT; omega)) (by omega) (c4 s hs).2.2 : R (10*s+5) (3)))
  have n59 : R (6*s+1) (12*s-4) := tr n57 (cst (st (10*s+5) (by unfold inT; omega)) (by omega) (c9 s hs).2.1 : R (2*s-5) (12*s-4))
  have n60 : R (6*s+1) (10*s+1) := tr n58 (hR.symm (cst (st (2*s-1) (by unfold inT; omega)) (by omega) (c9 s hs).1 : R (10*s+1) (10*s+5)))
  have n61 : R (6*s+1) (3*s-2) := tr n59 (cst (st (4) (by unfold inT; omega)) (by omega) (c5 s hs).1 : R (12*s-4) (3*s-2))
  have n62 : R (6*s+1) (3*s+1) := tr n60 (hR.symm (cst (st (9*s-1) (by unfold inT; omega)) (by omega) (c14 s hs).2.1 : R (3*s+1) (10*s+1)))
  have n63 : R (6*s+1) (6*s-2) := tr n61 (cst (st (9*s+2) (by unfold inT; omega)) (by omega) (c16 s hs).2.2 : R (3*s-2) (6*s-2))
  have n64 : R (6*s+1) (10*s+2) := tr n62 (hR.symm (cst (st (2*s-2) (by unfold inT; omega)) (by omega) (c8 s hs).1 : R (10*s+2) (3*s+1)))
  have n65 : R (6*s+1) (4*s+2) := tr n63 (cst (st (6*s+2) (by unfold inT; omega)) (by omega) (c6 s hs).2.1 : R (6*s-2) (4*s+2))
  have n66 : R (6*s+1) (12*s-3) := tr n64 (hR.symm (cst (st (3) (by unfold inT; omega)) (by omega) (c4 s hs).1 : R (12*s-3) (10*s+2)))
  have n67 : R (6*s+1) (4*s) := tr n65 (cst (st (8*s-2) (by unfold inT; omega)) (by omega) (c1 s hs).2.1 : R (4*s+2) (4*s))
  have n68 : R (6*s+1) (5*s-2) := tr n66 (hR.symm (cst (st (7*s+2) (by unfold inT; omega)) (by omega) (c15 s hs).2.1 : R (5*s-2) (12*s-3)))
  have n69 : R (6*s+1) (8*s) := tr n67 (cst (st (8*s) (by unfold inT; omega)) (by omega) (sg s hs) : R (4*s) (8*s))
  have n70 : R (6*s+1) (4*s+4) := tr n68 (cst (Gg00 (s-6) (by omega)) (by omega) (by omega) : R (5*s-2) (4*s+4))
  have n71 : R (6*s+1) (5*s+3) := tr n68 (hR.symm (cst (e0 (0) (by omega)).2.2 (by omega) (by omega) : R (5*s+3) (5*s-2)))
  have n72 : R (6*s+1) (2) := tr n69 (cst (st (4*s) (by unfold inT; omega)) (by omega) (c1 s hs).2.2 : R (8*s) (2))
  have n73 : R (6*s+1) (6*s-3) := tr n70 (hR.symm (cst (e0 (s-6) (by omega)).2.2 (by omega) (by omega) : R (6*s-3) (4*s+4)))
  have n74 : R (6*s+1) (8*s-1) := tr n72 (cst (st (12*s-2) (by unfold inT; omega)) (by omega) (c0 s hs).1 : R (2) (8*s-1))
  have n75 : R (6*s+1) (4*s+3) := tr n73 (hR.symm (cst (e1 (s-6) (by omega)).2.2 (by omega) (by omega) : R (4*s+3) (6*s-3)))
  have n76 : R (6*s+1) (4*s+1) := tr n74 (cst a2 (by omega) (by omega) : R (8*s-1) (4*s+1))
  refine ⟨n74, ?_⟩
  intro y h2 hy
  have A00 : ∀ j, j < s-5 → R (6*s+1) (5*s-2 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n68 (cst (Gg00 (j-0) (by omega)) (by omega) (by omega))
  have A01 : ∀ j, j < s-5 → R (6*s+1) (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n18 (cst (Gg01 (j-0) (by omega)) (by omega) (by omega))
  have A02 : ∀ j, j < s-5 → R (6*s+1) (7*s-3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n9 (cst (Gg02 (j-0) (by omega)) (by omega) (by omega))
  have A10 : ∀ j, j < s-5 → R (6*s+1) (5*s+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n71 (cst (Gg10 (j-0) (by omega)) (by omega) (by omega))
  have A11 : ∀ j, j < s-5 → R (6*s+1) (12*s-6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n7 (cst (Gg11 (j-0) (by omega)) (by omega) (by omega))
  have A12 : ∀ j, j < s-5 → R (6*s+1) (7*s+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n27 (cst (Gg12 (j-0) (by omega)) (by omega) (by omega))
  have A20 : ∀ j, j < s-5 → R (6*s+1) (3*s+2 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n43 (cst (Gg20 (j-0) (by omega)) (by omega) (by omega))
  have A21 : ∀ j, j < s-5 → R (6*s+1) (12*s-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n11 (cst (Gg21 (j-0) (by omega)) (by omega) (by omega))
  have A22 : ∀ j, j < s-5 → R (6*s+1) (9*s+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n21 (cst (Gg22 (j-0) (by omega)) (by omega) (by omega))
  have A30 : ∀ j, j < s-5 → R (6*s+1) (3*s-3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n41 (cst (Gg30 (j-0) (by omega)) (by omega) (by omega))
  have A31 : ∀ j, j < s-5 → R (6*s+1) (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n24 (cst (Gg31 (j-0) (by omega)) (by omega) (by omega))
  have A32 : ∀ j, j < s-5 → R (6*s+1) (9*s-3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n5 (cst (Gg32 (j-0) (by omega)) (by omega) (by omega))
  exact cov s hs (fun y => R (6*s+1) y)
    (fun j hj => ⟨A00 j hj, A01 j hj, A02 j hj⟩)
    (fun j hj => ⟨A10 j hj, A11 j hj, A12 j hj⟩)
    (fun j hj => ⟨A20 j hj, A21 j hj, A22 j hj⟩)
    (fun j hj => ⟨A30 j hj, A31 j hj, A32 j hj⟩)
    n31 n74 n75 n72 n33 n67 n48 n6 n8 n4 n46 n0 n56 n64 n57 n45 n61 n13 n35 n42 n65 n28 n50 n10 n55 n62 n34 n47 n58 n59 n51 n17 n38 n22 n30 n12 n37 n1 n44 n53 n32 n19 n49 n36 n60 n54 n16 n66 n63 n40 n15 n25 n14 n52 n69 n2 n76 y h2 hy

theorem pins (s : ℕ) (hs : 6 ≤ s) : Pins (12*s) (6*s+1) (8*s-1) (phi s) (2) (4*s-2) (8*s-1) (8*s) (1) (4*s-1) (6*s+1) (6*s) (8*s-1) (6*s) where
  he := by unfold Ad; omega
  hf := by unfold Ad; omega
  Te := by unfold inT; omega
  Tf := by unfold inT; omega
  h1 := (show phi s (12*s-(2)) = 8*s-1 by rw [show 12*s-(2) = 12*s-2 by omega]; exact (c0 s hs).1)
  h2 := by rw [(c1 s hs).1]; unfold Ad; omega
  h3 := by unfold Ad; omega
  h4 := by rw [(show phi s (12*s-(4*s-2)) = 6*s by rw [show 12*s-(4*s-2) = 8*s+2 by omega]; exact (c2 s hs).1)]; unfold Ad; omega
  h5 := by rw [(c3 s hs).1]; unfold Ad; omega
  h6 := by unfold Ad; omega
  hP := by omega
  hQ := by omega
  hd := by omega
  lt := by omega
  dis := by omega

theorem good (s : ℕ) (hs : 6 ≤ s) (h3 : s % 3 ≠ 2) : Good (12*s) (6*s+1) (8*s-1) (phi s) where
  b1 := by omega
  b2 := by omega
  ne := by omega
  ns := by omega
  c1 := cop_small (6*s+1) (12*s) 2 1 2 (by omega) (by omega) (by omega) (by omega)
  c2 := cop_small (8*s-1) (12*s) 3 2 3 (by omega) (by omega) (by omega) (by omega)
  facts := facts s hs

end P2b


/-! ### The two sizes below the family: `n = 22` and `n = 34` -/

namespace C7

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
private def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

/-- `f x`, with `x` evaluated first. -/
private def fc (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k+1)) x
lemma fc_eq (x : ℕ) (f : ℕ → Bool) : fc x f = f x := by cases x <;> rfl
lemma Br_symm {b1 b2 v u : ℕ} (h : Br b1 b2 v u) : Br b1 b2 u v := by unfold Br at *; omega

private def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

theorem formPerm_nxt {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (u : Fin n) (hu : u ∈ l) :
    l.formPerm u = nxt l u := by
  have hi := List.idxOf_lt_length_of_mem hu
  have h := List.formPerm_apply_getElem l hl (l.idxOf u) hi
  rw [List.getElem_idxOf] at h
  rw [h, nxt, List.getD_eq_getElem]

theorem triRot_of_table (n b1 b2 : ℕ) (T : Fin n → List (Fin n))
    (nd : ∀ v, (T v).Nodup ∧ 2 ≤ (T v).length)
    (mem : ∀ v u, u ∈ T v ↔ Br b1 b2 v.val u.val)
    (tri : ∀ v, ∀ u ∈ T v, nxt (T (nxt (T v) u)) v = u) :
    TriRot (fun i j : Fin n => Br b1 b2 i.val j.val) (fun v => (T v).formPerm) := by
  have hs : ∀ v u, (T v).formPerm u ≠ u ↔ u ∈ T v := by
    intro v u
    rw [← Equiv.Perm.mem_support, List.support_formPerm_of_nodup _ (nd v).1, List.mem_toFinset]
    intro x hx
    have := (nd v).2
    simp [hx] at this
  refine ⟨fun v => List.isCycle_formPerm (nd v).1 (nd v).2, fun v u => ?_, fun u v h => ?_⟩
  · rw [hs, mem]
  · have hu : u ∈ T v := (mem v u).2 (Br_symm h)
    have hw : nxt (T v) u ∈ T v := by
      rw [← formPerm_nxt _ (nd v).1 _ hu]
      exact (hs v _).1 (fun e => (hs v u).2 hu ((T v).formPerm.injective e))
    have hv : v ∈ T (nxt (T v) u) := by
      rw [mem] at hw ⊢; exact Br_symm hw
    show (T ((T v).formPerm u)).formPerm v = u
    rw [formPerm_nxt _ (nd v).1 _ hu, formPerm_nxt _ (nd _).1 _ hv]
    exact tri v u hu

/-! Checks on tables of natural numbers, cheap for the kernel. -/
private def ix (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => bif Nat.beq a k then 0 else ix k l + 1
private def nodB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodB l
private def adB (b1 b2 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || Nat.beq v b2)) && (!Nat.beq (u+1) v || (Nat.beq u b1 || Nat.beq u b2)))
private def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
private def rowOK (n b1 b2 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
  nodB (d.getD v []) && (Nat.ble 2 (d.getD v []).length && ((d.getD v []).all (fun u => Nat.blt u n && adB b1 b2 v u) &&
    (Nat.ble ((List.range n).filter (adB b1 b2 v)).length (d.getD v []).length &&
      (d.getD v []).all (fun u => Nat.beq (nxN (d.getD (nxN (d.getD v []) u) []) v) u))))

lemma nodB_ok (l : List ℕ) (h : nodB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun m => ?_, ih h.2⟩
    have := h.1 a m
    simp at this

lemma adB_iff (b1 b2 v u : ℕ) : adB b1 b2 v u = true ↔ Br b1 b2 v u := by
  unfold Br
  simp only [adB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  omega

lemma ix_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    (l.map (Fin.ofNat n)).idxOf (Fin.ofNat n k) = ix k l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [List.map_cons, List.idxOf_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ix]
    by_cases c : a = k
    · subst c; simp
    · have h1 : Fin.ofNat n a ≠ Fin.ofNat n k := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk] at this
        exact c this
      have h2 : Nat.beq a k = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact c
      rw [h2, beq_eq_false_iff_ne.2 h1]

lemma nxt_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    nxt (l.map (Fin.ofNat n)) (Fin.ofNat n k) = Fin.ofNat n (nxN l k) := by
  unfold nxt nxN
  rw [ix_map n k hk l hl, List.length_map, List.getD_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A table of numbers all of whose rows pass `rowOK` is a triangular rotation of the path complement. -/
theorem table_nat (n b1 b2 : ℕ) [NeZero n] (d : List (List ℕ)) (h : ∀ v < n, rowOK n b1 b2 d v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  have H : ∀ v : Fin n, (d.getD v.val []).Nodup ∧ 2 ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], u < n ∧ Br b1 b2 v.val u) ∧
      ((List.range n).filter (adB b1 b2 v)).length ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], nxN (d.getD (nxN (d.getD v.val []) u) []) v.val = u) := by
    intro v
    have := h v.val v.isLt
    simp only [rowOK, Bool.and_eq_true, List.all_eq_true, adB_iff, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at this
    exact ⟨nodB_ok _ this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have val : ∀ k < n, (Fin.ofNat n k).val = k := fun k hk => Nat.mod_eq_of_lt hk
  have mm : ∀ v u : Fin n, u ∈ (d.getD v.val []).map (Fin.ofNat n) ↔ u.val ∈ d.getD v.val [] := by
    intro v u
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [val k ((H v).2.2.1 k hk).1]; exact hk
    · intro hu; exact ⟨u.val, hu, Fin.ext (val _ u.isLt)⟩
  refine ⟨_, triRot_of_table n b1 b2 (fun v => (d.getD v.val []).map (Fin.ofNat n)) ?_ ?_ ?_⟩
  · intro v
    refine ⟨List.Nodup.map_on ?_ (H v).1, by rw [List.length_map]; exact (H v).2.1⟩
    intro x hx y hy e
    have := congrArg Fin.val e
    rwa [val x ((H v).2.2.1 x hx).1, val y ((H v).2.2.1 y hy).1] at this
  · intro v u
    rw [mm]
    constructor
    · intro hu
      exact ((H v).2.2.1 _ hu).2
    · intro a
      have s : d.getD v.val [] ⊆ (List.range n).filter (adB b1 b2 v) := by
        intro x hx
        rw [List.mem_filter, List.mem_range, adB_iff]
        exact (H v).2.2.1 x hx
      have p := (List.Nodup.subperm (H v).1 s).perm_of_length_le (H v).2.2.2.1
      rw [p.mem_iff, List.mem_filter, List.mem_range, adB_iff]
      exact ⟨u.isLt, a⟩
  · intro v u hu
    have hu' := (mm v u).1 hu
    have e : u = Fin.ofNat n u.val := Fin.ext (val _ u.isLt).symm
    have ev : v = Fin.ofNat n v.val := Fin.ext (val _ v.isLt).symm
    have b := fun x hx => ((H v).2.2.1 x hx).1
    have w : nxN (d.getD v.val []) u.val < n := by
      have pos : 0 < (d.getD v.val []).length := by have := (H v).2.1; omega
      unfold nxN
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ pos)]
      exact b _ (List.getElem_mem _)
    show nxt ((d.getD (nxt ((d.getD v.val []).map (Fin.ofNat n)) u).val []).map (Fin.ofNat n)) v = u
    have e1 : nxt ((d.getD v.val []).map (Fin.ofNat n)) u = Fin.ofNat n (nxN (d.getD v.val []) u.val) := by
      conv_lhs => rw [e]
      exact nxt_map n _ u.isLt _ b
    rw [e1, val _ w]
    have b2 := fun x hx => ((H ⟨_, w⟩).2.2.1 x hx).1
    have nm := nxt_map n _ v.isLt _ b2
    rw [← ev] at nm
    refine nm.trans (Eq.trans (congrArg (Fin.ofNat n) ?_) e.symm)
    exact (H v).2.2.2.2 _ hu'

/-! Fixed sizes: the kernel checks the whole table. A row is one number, the vertex after `u` is its digit `u` in base 256. -/
private def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
private def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
private def nb (n b1 b2 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1 <<< (v-1))))
private def dn (n b1 b2 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1)
private def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
private def rowF (n b1 b2 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
private def walk (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, u => u :: walk R k (dig R u)

lemma walk_len (R k u : ℕ) : (walk R k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [walk, ih]

lemma walk_get (R k u i : ℕ) (h : i < k) : (walk R k u).getD i 0 = (dig R)^[i] u := by
  induction k generalizing u i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [walk, Function.iterate_succ_apply] using ih (dig R u) i (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma go_ok (G : List ℕ) (R v s M : ℕ) : ∀ k u a, go G R v s M k u a = true →
    (dig R)^[k] u = s ∧ (walk R k u).Nodup ∧ (∀ x ∈ walk R k u, dig (gr G (dig R x)) v = x ∧ a.testBit x = false) ∧
      ∀ x, M.testBit x = true ↔ a.testBit x = true ∨ x ∈ walk R k u := by
  intro k
  induction k with
  | zero =>
    intro u a h
    have h : (Nat.beq u s && Nat.beq a M) = true := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, List.nodup_nil, by simp [walk], by simp [walk]⟩
  | succ k ih =>
    intro u a h
    have h : (Nat.beq ((a >>> u)%2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (a ||| (1 <<< u)) fun a' => go G R v s M k w a') = true := h
    simp only [fc_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := ih _ _ h5
    have bt : a.testBit u = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h3]; rfl
    refine ⟨by rw [Function.iterate_succ_apply]; exact i1, List.nodup_cons.2 ⟨fun m => ?_, i2⟩, fun x hx => ?_, fun x => ?_⟩
    · have := (i3 u m).2
      simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at this
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h4, bt⟩
      · refine ⟨(i3 x hx).1, ?_⟩
        have := (i3 x hx).2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · rw [i4, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      show _ ↔ _ ∨ x ∈ u :: walk R k (dig R u)
      rw [List.mem_cons, eq_comm (a := u), or_assoc]

lemma nb_ok {n b1 b2 v : ℕ} (hv : v < n) (x : ℕ) : (nb n b1 b2 v).testBit x = true ↔ x < n ∧ Br b1 b2 v x := by
  have e : ∀ (c : Bool) (y : ℕ), (bif c then 0 else 1 <<< y).testBit x = (!c && decide (y = x)) := by
    intro c y; cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have b1' : (Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1))) = decide (v = b1 ∨ v = b2 ∨ n ≤ v+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq]
  have b2' : (Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1))) = decide (v = 0 ∨ v = b1+1 ∨ v = b2+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq]
  have f0 : (1 <<< v).testBit x = decide (v = x) := by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold nb Br
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, f0, e, e, b1', b2']
  by_cases h1 : x < n <;> by_cases h2 : v = x <;> by_cases h3 : v + 1 = x <;> by_cases h4 : v - 1 = x <;>
    by_cases h5 : v = b1 ∨ v = b2 ∨ n ≤ v+1 <;> by_cases h6 : v = 0 ∨ v = b1+1 ∨ v = b2+1 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;> (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;> (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;> (first | rw [decide_eq_true h6] | rw [decide_eq_false h6]) <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | rfl | (exact absurd h (by decide)) | omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A cyclic walk without repeats: the next entry of the list is the digit. -/
lemma nxN_walk {R k s : ℕ} (nd : (walk R k s).Nodup) (cl : (dig R)^[k] s = s) {u : ℕ} (hu : u ∈ walk R k s) :
    nxN (walk R k s) u = dig R u ∧ dig R u ∈ walk R k s := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hk := walk_len R k s
  have g : ∀ j (hj : j < (walk R k s).length), (walk R k s)[j] = (dig R)^[j] s := by
    intro j hj
    rw [← walk_get R k s j (by omega), List.getD_eq_getElem _ _ hj]
  have ixe : ∀ (l : List ℕ) (x : ℕ), ix x l = l.idxOf x := by
    intro l x
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [ix, List.idxOf_cons, ih]
      by_cases c : a = x
      · subst c; simp
      · rw [beq_eq_false_iff_ne.2 c, show Nat.beq a x = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c]
  have e : nxN (walk R k s) (walk R k s)[i] = dig R (walk R k s)[i] := by
    have p : (i+1) % (walk R k s).length < (walk R k s).length := Nat.mod_lt _ (by omega)
    rw [nxN, ixe, nd.idxOf_getElem, List.getD_eq_getElem _ _ p, g, g, ← Function.iterate_succ_apply' (dig R)]
    by_cases c : i + 1 < k
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have e : i+1 = k := by omega
      rw [show (i+1) % (walk R k s).length = 0 by rw [hk, e, Nat.mod_self], show i.succ = k from e, cl]; rfl
  refine ⟨e, ?_⟩
  rw [← e, nxN, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  exact List.getElem_mem _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tableF (n b1 b2 : ℕ) [NeZero n] (G : List ℕ) (h : ∀ v < n, rowF n b1 b2 G v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  let w : ℕ → List ℕ := fun v => walk (gr G v) (dn n b1 b2 v) ((v+2)%n)
  let d : List (List ℕ) := (List.range n).map w
  have hd : ∀ v < n, d.getD v [] = w v := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa [d] using hv)]; simp [d]
  have H : ∀ v < n, 2 ≤ (w v).length ∧ (dig (gr G v))^[dn n b1 b2 v] ((v+2)%n) = (v+2)%n ∧ (w v).Nodup ∧
      (∀ x ∈ w v, dig (gr G (dig (gr G v) x)) v = x) ∧ ∀ x, x ∈ w v ↔ x < n ∧ Br b1 b2 v x := fun v hv => by
    have := h v hv
    simp only [rowF, fc_eq, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨i1, i2, i3, i4⟩ := go_ok _ _ _ _ _ _ _ _ this.2
    refine ⟨by rw [walk_len]; exact this.1, i1, i2, fun x hx => (i3 x hx).1, fun x => ?_⟩
    rw [← nb_ok hv, i4]; simp [w]
  refine table_nat n b1 b2 d fun v hv => ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := H v hv
  have nbn : ∀ l : List ℕ, l.Nodup → nodB l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have := List.nodup_cons.1 hl
      simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
      exact ⟨fun b hb e => this.1 (e ▸ hb), ih this.2⟩
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
  rw [hd v hv]
  refine ⟨nbn _ a3, a1, fun u hu => ⟨((a5 u).1 hu).1, (adB_iff _ _ _ _).2 ((a5 u).1 hu).2⟩, ?_, fun u hu => ?_⟩
  · refine (List.Nodup.subperm (List.nodup_range.filter _) fun x hx => ?_).length_le
    rw [List.mem_filter, List.mem_range, adB_iff] at hx
    exact (a5 x).2 hx
  · obtain ⟨e, m⟩ := nxN_walk a3 a2 hu
    have wl := (a5 _).1 m
    rw [e, hd _ wl.1]
    obtain ⟨c1, c2, c3, c4, c5⟩ := H _ wl.1
    rw [(nxN_walk c3 c2 ((c5 v).2 ⟨hv, Br_symm wl.2⟩)).1]
    exact a4 u hu

/-- Rows given as numbers, grouped by 16. -/
private def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | R :: l, i, g, G, f => bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => pk l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => pk l (i+1) g' G f
lemma pk_ex (l : List ℕ) : ∀ i g G, ∃ G', ∀ f, pk l i g G f = f G' := by
  induction l with
  | nil => exact fun i g G => ⟨G ++ [g], fun f => rfl⟩
  | cons x l ih =>
    intro i g G
    simp only [pk, fc_eq]
    cases Nat.beq i 15
    · exact ih _ _ _
    · exact ih _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A drawing given row by row. -/
theorem rowsN (n b1 b2 : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n b1 b2 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  obtain ⟨G, hG⟩ := pk_ex l 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

lemma pbr {n : ℕ} (i j : Fin n) : Br n n i.val j.val ↔ (i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) := by
  have := i.isLt; have := j.isLt
  have e : i ≠ j ↔ i.val ≠ j.val := not_congr Fin.ext_iff
  rw [e]; unfold Br; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The same for the complement of the path. -/
theorem pathRows (n : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n n n G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  obtain ⟨τ, hτ⟩ := rowsN n n n l h
  exact ⟨τ, hτ.cyc, fun v u => (hτ.supp v u).trans (pbr v u), fun u v g => hτ.tri u v ((pbr u v).2 g)⟩

end C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_38 : ∃ τ : Fin 38 → Equiv.Perm (Fin 38), TriRot (adj 38) τ :=
  C7.pathRows 38 [0x101e0b04071d0d090a231513160c1f18050f241a2119060311221b1c141220020817250e0000,0xa11250c051e0e0b221614170d1f190610231b081a070412211c1d151320030918240f000000,0xc0b12240d250f211715180e1f1a0711221c091b080513001d1e161420040a19231000000006,0xd0c132324101816190f1f1b0812211d0a1c090614011e25171520050b1a2211000000070e,0x19010e0d142311171a101f1c0913001e0b1d0a0715022524181620060c1b2112000000080f22,0x181a020f0e22121b111f1d0a1401250c1e0b0816032423191720070d1c001300000009102115,0x1e191b03101c13121f210b1502240d250c09170423221a1820080e1d01140000000a1100160f,0x131d1a1c04001411250c1603230e240d0a1805221f1b1920090f1e02150000000b1201171021,0x1f141e1b1d0115240d1704220f230e0b190621001c1a200a102503160000000c130218111205,0x231f15251c02160e18052110220f0c1a0700011d1b200b112404170000000d1403191213061e,0xf221f162403171906001121100d1b0801021e1c200c122305180000000e15041a131407251d,0x1a10211f17041807011200110e1c090203251d200d132206190000000f16051b141508241e23,0x81b11001f0519021301120f1d0a0304241e200e1421071a0000001017061c15160923252218,0x3091c1201061a140213101e0b04052325200f1500081b0000001118071d16170a222421191f,0x15040a1d13071b031411250c0506222420101601091c0000001219081e17180b2123001a1f02,0x416050b1e081c1512240d06072123201117020a1d000000131a092518190c0022011b1f0314,0x160517060c091d13230e07080022201218030b1e000000141b0a24191a0d0121021c1f041525,0x14170618000a07220f08090121201319040c25000000151c0b231a1b0e021e031d1f0516240d,0x21151807190b2510090a020020141a050d24000000161d0c221b1c0f0301041e1f0617230e08,0x11001619080c240a0b030120151b060e23000000171e0d211c1d10040205251f0718220f091a,0xb1201171a0d230c040220161c070f2200000018250e001d1e11050306241f081921100a1b09,0xd0c1302180e22050320171d08102100000019240f011e2512060407231f091a00110b1c0a1b,0x60e0d14030f210420181e0911000000001a231002252413070508221f0a1b01120c1d0b1c19,0x5070f0e1510002019250a12010000001b221103242314080609211f0b1c02130d1e0c1d1a04,0x200608100f11011a240b13020000001c21120423221509070a001f0c1d03140e250d1e1b0516,0x1b200709111202230c14030000001d0013052221160a080b011f0d1e04150f240e251c061710,0x221c20080a13030d15040000001e0114062100170b090c021f0e25051610230f241d07181112,0xe211d200914041605000000250215070001180c0a0d031f0f240617112210231e081912130b,0x170f001e06150525000000240316080102190d0b0e041f102307181221112220091a13140c0a,0x71810012516060000002304170902031a0e0c0f051f1122081913001221240a1b14150d0b20,0x1c08191102170000002205180a03041b0f0d1006071221091a14011300230b2515160e0c2024,0x1213141516000000100f0e0d0c0b0a090807060504030201002122232425111d1c1b1a191817,0x2030405000000010006222324251e1d1c1b1a191817161514131211100f0e0d0c0b0a090807,0x1d0a030000000c0f0809241412150b1f17040e25190618050210231a1b13001c0107161e0d11,0x9020000001b0b1c0e0708251311140a1f16030d1e18051704010f24191a1210200006151d0c,0x10000000b1a0a081b0d06071e121013091f15020c1d17041603000e251819110f202105141c,0xa1b190900071a0c05061d110f12081f14010b1c16031502210d1e1718100e20220413,0x91a12180806211e190b04051c100e11071f13000a1b15021401220c1d16170f0d202303] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_50 : ∃ τ : Fin 50 → Equiv.Perm (Fin 50), TriRot (adj 50) τ :=
  C7.pathRows 50 [0x70615241e2017080c182d0d2b21262c2a1027091f05120214162919221d2f0b280a03231b040f111c0e302e25311a130000,0x22080716311f2118090d190e2a262b29112c0a200613031517281a231e2e0c270b04241c0510121d0f2f2d25301b14000000,0x2623090817302022190a0e0f292a28122b0b210714041618271b241f2d0d000c05311d0611131e102e2c252f1c150000001a,0x2926240a09182f21231a0b102827132a0c220815051719001c31202c0e010d06301e0712141f112d2b252e1d160000001b0f,0x2826310b0a192e22241b112714290d23091606181a011d30212b0f020e072f1f08131520122c2a252d1e170000001c100c,0x15012726300c0b1a2d23311200280e240a1707191b021e2f222a10030f082e2009141621132b29252c1f180000001d110d1c,0x27160200262f0d0c1b2c2413010f310b18081a1c031f2e2329110410092d210a151722142a28252b20190000001e120e1d30,0x1000170301262e0e0d1c2b1402300c19091b1d04202d24281205110a2c220b161823152927252a211a0000001f130f1e2f31,0x2f1101180402262d0f0e1d15030d1a0a1c1e05212c31271306120b2b230c1719241628002529221b0000002014101f2e302a,0xe2e1202190503262c100f16041b0b1d1f06222b30001407130c2a240d181a311727012528231c000000211511202d2f291e,0x1c0f2d13031a0604262b1117050c1e2007232a2f011508140d29310e191b301800022527241d000000221612212c2e281f10,0xd1d102c14041b0705262a18061f210824292e021609150e28300f1a1c2f1901032500311e000000231713222b2d27201112,0x200e1e112b15051c0806221907310926282d03170a160f272f101b1d2e1a02042501301f000000241814232a2c0021121329,0x23210f1f122a16061d09071a080a30272c04180b1710002e111c1e2d1b030525022f2000000031191524292b012213142826,0xb24221020132917071e0a1b092f002b05190c1811012d121d1f2c1c040625032e21000000301a1631282a02231415272608,0x2e0c31231121142818081f1c0a012a061a0d1912022c131e202b1d050725042d220000002f1b17302729032415160026090b,0x22d0d30241222152719091d0b29071b0e1a13032b141f212a1e060825052c230000002e1c182f00280431161701260a0c20,0x28032c0e2f31132316001a1e0c081c0f1b14042a152022291f070925062b240000002d1d192e01270530171802260b0d210a,0x927042b0f2e30142417011f0d1d101c1505291621232820080a25072a310000002c1e1a2d0200062f181903260c0e220b1b,0x1e0a00052a102d2f153118200e111d1606281722242721090b250829300000002b1f1b2c0301072e191a04260d0f230c1c02,0x121f0b010629112c2e1630210f1e17072718233100220a0c2509282f0000002a201c2b0402082d1a1b05260e10240d1d0319,0x1f13200c020728122b2d17221018080019243001230b0d250a272e00000029211d2a0503092c1b1c06260f11310e1e041a2f,0x192014210d030827132a2c231109011a312f02240c0e250b002d00000028221e2906040a2b1c1d07261012300f1f051b2e18,0xa1a2115220e04090014292412021b302e03310d0f250c012c00000027231f2807050b2a1d1e082611132f1020061c2d192b,0x30b1b2216230f050a011531131c2f2d04300e10250d022b0000000024202708060c291e1f092612142e1121071d2c1a2a28,0x1d040c1c23172410060b0230142e2c052f0f11250e032a0000000131210009070d281f200a2613152d1222081e2b1b292716,0x2d1e050d1d24183111070c2f152b062e1012250f0429000000023022010a080e2720210b2614162c1323091f2a1c28001703,0x2a2c1f060e1e31193012082e16072d111325100528000000032f23020b090f0021220c2615172b14240a20291d270118040d,0x8292b20070f1f301a2f132d172c121425110627000000042e24030c0a100122230d2616182a15310b21281e000219050e09,0x2b09282a210810202f1b2e2c18131525120700000000052d31040d0b110223240e2617192916300c22271f01031a060f0a14,0x142a0a2729220911212e1c2b191625130801000000062c30050e0c120324310f26181a28172f0d23002002041b07100b152d,0x1715290b2528230a1222002a1a2d140902000000072b2f060f0d130431301026191b27182e0e24012103051c08110c162c1d,0x251816280c0127240b1323291b150a03000000082a2e07100e1405302f11261a1c00192d0f31022204061d09120d172b1e2c,0x16251917270d0200310c14281c0b0400000009292d08110f15062f2e12261b1d011a2c1030032305071e0a130e182a1f2b24,0x2417251a18000e0301300d0c1d050000000a282c09121016072e2d13261c1e021b2b112f042706081f0b140f1929202a3115,0x60d18251b19010f04022f001e0000000b272b0a131117082d2c14261d1f031c2a122e05310709200c15101a28212930160e,0xc070e191f1c1a021005030100000031002a0b141218092c2b15261e20041d29132d0630080a210d16111b2722282f170f2e,0x2c2b2a29282700010203040000002e2f30312d232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605,0x18191a1b1c1d1e1f202100000017161514131211100f0e0d0c0b0a090807060504030201002228292a2b2c2d2e2f30312423,0x514231d0016070b170000002c06200c2d2b0f2e081e04110113152a18211c300a290902221a030e101b0d312f252419121f,0x13221c1e15060a160000000b2d04051f262e2c0e2f071d03100012142b17201b31092a08012119020d0f1a0c243025231811,0x211b1d14050915000000100a2e1203041e262f2d0d30061c020f2711132c161f1a24082b07002018010c0e190b2331252217,0x1a1c130408140000000f16092f201102031d26302e0c31051b010e2810122d151e1923072c06271f17000b0d180a22242521,0x1b120307130000000e15200830191f1001021c26312f0b24041a000d290f112e141d1822062d05281e16270a0c1709212325,0x110206120000000d141f2507311a181e0f00011b2624300a230319270c2a0e102f131c1721052e04291d1528090b16082022,0x105110000000c131e2521061f1019171d0e24001a26233109220218280b2b0d0f30121b1620042f032a1c1429080a150727,0x4100000000b121d25201e0523000f18161c0d28271926222408210117290a2c0c0e31111a151f0330022b1b132a07091406,0xf0000000a111c251f1d05042203270e17151b0c292818262123072000162a092d0b0d241019141e0231012c1a122b060813,0x9101b251e1c041203210e02280d16141a0b2a2917262022061f27152b082e0a0c230f18131d0124002d19112c0507,0x80f1a251d1b0311060220220d01290c1513190a2b2a16261f21051e28142c072f090b240e17121c0023272e18102d04] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_62 : ∃ τ : Fin 62 → Equiv.Perm (Fin 62), TriRot (adj 62) τ :=
  C7.pathRows 62 [0x390f143d0e330d181c1f04062f2d1b3038173713072b1d3a201508321912272e1005343135221e03232126280b0c1a3c3b2c36240229252a1116090a0000,0x213810153c0f320e191d2005072e2c1c2f37183614081e391609311a13272d1106333034231f042422262a0c0d1b3b3a2b352503283d2912170a0b000000,0x17223711163b10310f1a1e2106082d2b1d2e361935151f380a301b14272c1207322f33242005252326290d0e1c3a392a343d04003c2813180b0c00000009,0xb18233612173a1130101b1f2207092c2a1e2d351a3420372f1c15272b1308312e322521063d2426280e0f1d393829333c05013b0014190c0d0000000a16,0x2e0c192435131839122f111c2023080a2b291f2c341b21361d16272a1409302d313d22073c2526000f101e383728323b06023a01151a0d0e0000000b1733,0x1e2d0d1a2534141938132e121d2124090b2a28202b332235172729150a2f2c303c23083b3d260110111f373600313a07033902161b0e0f0000000c18321c,0x181f2c0e1b3d33151a37142d131e22250a0c2900212a23342728160b2e2b2f3b24093a3c2602111220363501303908043803171c0f100000000d19311d32,0x2719202b0f1c3c32161b36152c141f233d0b0d280122243300170c2d2a2e3a250a393b26031213213534022f3809053704181d10110000000e1a301e3129,0x1271a212a101d3b31171c35162b1520243c0c0e00022532180d2c292d393d0b383a26041314223433032e370a063605191e11120000000f1b2f1f302823,0x1902271b2229111e3a30181d34172a1621253b0d0f013d310e2b282c383c0c373926051415233332042d360b0735061a1f1213000000101c2e202f002403,0xf1a03271c2328121f392f191e33182917223d3a0e103c302a002b373b0d363826061516243231052c350c0834071b201314000000111d2d212e01250402,0x29101b04271d24001320382e1a1f32192818233c390f3b2f012a363a0e353726071617253130062b340d0933081c211415000000121e2c222d023d050311,0x228111c05271e25011421372d1b20311a0019243b383a2e2935390f3436260817183d302f072a330e0a32091d221516000000131f2b232c033c06041210,0x280300121d06271f3d021522362c1c21301b011a253a392d3438103335260918193c2f2e0829320f0b310a1e23161700000014202a242b043b0705131137,0x33000401131e0727203c031623352b1d222f1c021b3d382c37113234260a191a3b2e2d092831100c300b1f241718000000152129252a053a080614123639,0x3632010502141f0827213b041724342a1e232e1d031c372b123133260b1a1b3a2d2c0a0030110d2f0c202518190000001622283d2906390907151335383c,0x13353102060315200927223a05182533291f242d1e04362a3032260c1b1c392c2b0b012f120e2e0d213d191a0000001723003c2807380a08161434373b1d,0x2f14343003070416210a27233906193d322820252c1f352931260d1c1d382b2a0c022e130f2d0e223c1a1b0000001824013b0008370b09171533363a1e05,0x302e15332f04080517220b272438071a3c3126213d0034282b0e1d1e372a290d032d14102c0f233b1b1c0000001925023a0109360c0a18163235391f0620,0x262f2d16322e05090618230c272537081b3b3001223c33000f1e1f3629280e042c15112b10243a1c1d0000001a3d0339020a350d0b19173134382007212a,0x10262e2c17312d060a0719240d273d36091c3a2f022332011f203528000f052b16122a1125391d1e0000001b3c0438030b340e0c1a18303337210822293b,0x2011262d2b18302c070b081a250e273c350a1d392e0331022134000110062a171329123d381e1f0000001c3b0537040c330f0d1b192f3236220923283a24,0x222112262c2a192f2b080c091b3d0f273b340b1e382d3003330102110729181428133c371f200000001d3a0636050d32100e1c1a2e3135230a2400392504,0x32232213262b291a2e2a090d0a1c3c10273a330c1f372f040203120828191500143b3620210000001e390735060e31110f1d1b2d3034240b2501383d052c,0x331242314262a281b2d290a0e0b1d3b112739320d202e05041309001a1601153a3521220000001f380834070f3012101e1c2c2f33250c3d02373c062b36,0x504302524152629001c2c280b0f0c1e3a122738310e2d06140a011b170216393422230000002037093308102f13111f1d2b2e323d0d3c03363b072a3521,0x1506052f3d25162628011d2b000c100d1f39132737302c070b021c1803173833232400000021360a3209112e1412201e2a2d313c0e3b04353a082934220f,0xc1607062e3c3d172600021e2a010d110e20381427362b08031d1904183732242500000022350b310a122d1513211f292c303b0f3a05343909283323102f,0x40d1708072d3b3c182601031f29020e120f2137151e2a093d1a05193631252700000023340c300b132c16142220282b2f3a10390633380a003224112e35,0x1f050e1809082c3a3b192602042028030f1310223616290a1b061a35303d3c00000024330d2f0c142b17152321002a2e3911380732370b013125122d3427,0x2520060f190a092b393a1a26030521000410141123351c0b071b342f3c3b00000028320e2e0d152a1816242201292d3812370831360c02303d132c332717,0x81d2107101a0b0a2a38391b26040622010511151224000c1c332e3b3a0000003d310f2d0e16291917252302282c3713360930350d032f3c142b32271834,0x1d091e2208111b0c0b2937381c260507230206121613010d322d3a390000003c30102c0f17281a183d2403002b3614350a2f340e042e3b152a3127193325,0x311e0a1f2309121c0d0c2836371d2606082403071317020e2c39380000003b2f112b1018001b193c2504012a3515340b2e330f052d3a162930271a323d14,0x2b301f0b20240a131d0e0d0035361e26070925040814030f38370000003a2e122a1119011c1a3b3d0502293416330c2d3210062c3917282f271b313c1518,0x372a2f200c21250b141e0f0e0134351f26080a3d0509041036000000392d1329121a021d1b3a3c0603283317320d2c3111072b3818002e271c303b161915,0x3536292e210d223d0c151f100f0233342026090b3c060511000000382c1428131b031e1c393b0704003218310e2b3012082a3719012d271d2f3a171a160a,0x1c3435282d220e233c0d1620111003323321120a0c3b06000000372b1500143d041f1d383a0805013119300f2a2f130929361a022c271e2e39181b170b07,0x2a2928000102030405060708090a0b0c0d0e0f1011120000002c2d2e2f303132333435363738393a3b3c3d2b24232221201f1e1d1c1b1a19181716151413,0x90a0b0c0d0e0f101112131415161718191a1b1c1d0000000807060504030201001e292a2b2c2d2e2f303132333435363738393a3b3c3d2524232221201f,0xe13250d340c171b1e0305302e1a3139163800060000003b3a1f14073318111c2f0f04353236211d022220262c0a0b193d3c2d3723012a242b1015080912,0x12240c350b161a1d0204312f19323a153911050000001b3c0d3b1e130634171027300e03363337201c01211f262d090a18253d2e3822002b232c0f140708,0x230b360a15191c0103323018333b143a1004000000071a3d110c3c1d120535160f27310d023734381f1b00201e262e08091724252f3921282c222d0e1306,0xa370914181b0002333117343c133b0f030000000605191222100b3d1c110436150e27320c013835391e1a251f1d262f0708162324303a20292d212e0d28,0x380813171a2801343216353d123c0e02000000050411182409210f0a251b100337140d27330b0039363a1d19291e1c26300607152223313b1f2a2e202f0c,0x712161929003533153625113d0d010000000403100b17233908200e09241a0f0238130c27340a283a373b1c182a1d1b26310506142122323c1e2b2f1f30,0x1115182a28363414372410250c0000000003020f0a311622063a071f0d0823190e0139120b273509293b383c1b172b1c1a26320405132021333d1d2c301e,0x14172b2937351338230f240b2800000002010e09321d152110053b061e0c0722180d003a110a2736082a3c393d1a162c1b1926330304121f2034251c2d31,0x162c2a38361239220e230a2900000001000d08331c321420130f043c051d0b0621170c283b10092737072b3d3a2519152d1a1826340203111e1f35241b2e,0x2d2b3937113a210d22092a00000000280c07341b332f131f15120e033d041c0a0520160b293c0f082738062c253b2418142e191726350102101d1e36231a,0x2c3a38103b200c21082b00000028290b06351a343019121e2e14110d0225031b09041f150a2a3d0e072739052d243c2317132f1816263600010f1c1d3722,0x3b390f3c1f0b20072c000000292a0a05361935311821111d2d2f13100c0124021a08031e14092b250d06273a042e233d221612301715263728000e1b1c38,0x3a0e3d1e0a1f062d0000002a2b090437183632172039101c3c2e30120f0b0023011907021d13082c240c05273b032f2225211511311614263829280d1a1b,0xd251d091e052e0000002b2c080338173733161f3a1a0f1b3b3d2f31110e0a2822001806011c12072d230b04273c0230212420141032151326392a290c19,0x241c081d042f0000002c2d070239163834151e3b19180e1a0c3c253032100d092921281705001b11062e220a03273d013120231f130f331412263a2b2a0b,0x1b071c03300000002d2e06013a153935141d3c18170a0d19230b3d2431330f0c082a20291604281a10052f210902272500321f221e120e341311263b2c2b,0x61b02310000002e2f05003b143a36131c3d1716092c0c181a220a252332340e0b072b1f2a150329190f0430200801272428331e211d110d351210263c2d,0x1a01320000002f3004283c133b37121b251615082d2e0b1705192109242233350d0a062c1e2b14022a180e03311f0700272329341d201c100c36110f263d,0x33000000303103293d123c38111a241514072e2f250a161904182008232134360c09052d1d2c13012b170d02321e062827222a351c1f1b0f0b37100e26,0x340000003132022a25113d391019231413062f3024260915281803171f07222035370b08042e1c2d12002c160c01331d052927212b361b1e1a0e0a380f0d,0x3233012b2410253a0f1822131205303123260c081435291702161e06211f36380a07032f1b2e11282d150b00341c042a27202c371a1d190d09390e,0x3334002c230f243b0e1721121104313222260b0d07131e362a1601151d0520253739090602301a2f10292e140a28351b032b271f2d38191c180c083a] (by decide +kernel)


theorem tri_of_pattern (m d1 d2 : ℕ) (phi : ℕ → ℕ) (hg : Good m d1 d2 phi) (e f x x' q q' r r' P Q : ℕ)
    (hp : Pins m d1 d2 phi e f x x' q q' r r' P Q)
    (conn : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, inT m d1 d2 x → R (m - x) (phi x)) →
      R d1 (m - d1) → R d2 (m - d2) → R d1 d2 ∧ ∀ y, 2 ≤ y → y + 2 ≤ m → R d1 y) :
    ∃ τ : Fin (m + 2) → Perm (Fin (m + 2)), TriRot (adj (m + 2)) τ := by
  obtain ⟨rho, hrho, h0⟩ := g_base m d1 d2 phi hg conn
  obtain ⟨G, σ, h1, hG⟩ := g_patch m d1 d2 phi hg e f x x' q q' r r' P Q hp rho hrho h0
    (fun h a b => flip_triRot h a b)
  have hb := hg.b1
  have hd := hp.hd
  obtain ⟨-, -, -, -, -, -, n1, n2, n3, -⟩ := hp.dis
  exact g_fin m P Q hp.lt.1 (by omega) n1 n2 n3 G hG σ h1

theorem tri_two (s : ℕ) (hs : 3 ≤ s) :
    ∃ τ : Fin (12*s+2) → Perm (Fin (12*s+2)), TriRot (adj (12*s+2)) τ := by
  by_cases h6 : 6 ≤ s
  · by_cases h3 : s % 3 = 1
    · exact tri_of_pattern (12*s) (6*s+1) (8*s-1) (P2b.phi s) (P2b.good s h6 (by omega)) (2) (4*s-2) (8*s-1) (8*s) (1) (4*s-1) (6*s+1) (6*s) (8*s-1) (6*s) (P2b.pins s h6) (P2b.conn s h6)
    · exact tri_of_pattern (12*s) (6*s-1) (8*s+1) (P2a.phi s) (P2a.good s h6 h3) (12*s-2) (4*s+2) (10*s) (10*s+1) (2*s) (6*s+2) (6*s-2) (6*s-1) (10*s) (6*s-2) (P2a.pins s h6) (P2a.conn s h6)
  · interval_cases s
    · exact tri_38
    · exact tri_50
    · exact tri_62

namespace P11a

private def phi (s x : ℕ) : ℕ :=
  if x < 6*s+4 then
   if x < 3*s+2 then
    if x < 2*s-1 then
     if x < 2*s-5 then
      if 5 ≤ x ∧ x ≤ 2*s-7 ∧ (x-(5))%2 = 0 then 9*s+5 - 1*((x-(5))/2) else
      if 6 ≤ x ∧ x ≤ 2*s-6 ∧ (x-(6))%2 = 0 then 7*s+1 - 1*((x-(6))/2) else
      if x = 4 then 2*s-1 else
      if x = 2 then 2*s-5 else
      if x = 3 then 10*s+9 else
      x
     else
      if x = 2*s-5 then 10*s+12 else
      if x = 2*s-3 then 3 else
      if x = 2*s-4 then 2*s+3 else
      if x = 2*s-2 then 10*s+14 else
      x
    else
     if x < 2*s+3 then
      if x = 2*s then 6*s+2 else
      if x = 2*s+2 then 10*s+11 else
      if x = 2*s-1 then 10*s+6 else
      if x = 2*s+1 then 3*s+2 else
      x
     else
      if 2*s+5 ≤ x ∧ x ≤ 3*s-1 then 5 + 2*((3*s-1-x)) else
      if x = 2*s+3 then 8*s+10 else
      if x = 2*s+4 then 4*s else
      if x = 3*s then 4*s+5 else
      if x = 3*s+1 then 5*s+6 else
      x
   else
    if x < 4*s+6 then
     if x < 4*s then
      if 3*s+4 ≤ x ∧ x ≤ 4*s-2 then 12*s+3 - 2*((x-(3*s+4))) else
      if x = 3*s+2 then 7*s+6 else
      if x = 3*s+3 then 4*s+1 else
      if x = 4*s-1 then 4*s+4 else
      x
     else
      if x = 4*s then 6*s+5 else
      if x = 4*s+5 then 5*s+4 else
      if x = 4*s+2 then 3*s+1 else
      if x = 4*s+1 then 5*s+5 else
      if x = 4*s+4 then 4*s+6 else
      x
    else
     if x < 5*s+5 then
      if 4*s+8 ≤ x ∧ x ≤ 5*s+2 then 6 + 2*((5*s+2-x)) else
      if x = 4*s+7 then 2*s else
      if x = 5*s+4 then 3*s else
      if x = 4*s+6 then 4*s-1 else
      if x = 5*s+3 then 9*s+8 else
      x
     else
      if 5*s+7 ≤ x ∧ x ≤ 6*s+1 then 12*s+4 - 2*((x-(5*s+7))) else
      if x = 6*s+2 then 4*s+7 else
      if x = 5*s+6 then 4*s+2 else
      if x = 5*s+5 then 3*s+3 else
      if x = 6*s+3 then 9*s+6 else
      x
  else
   if x < 9*s+6 then
    if x < 7*s+7 then
     if x < 7*s+2 then
      if 6*s+7 ≤ x ∧ x ≤ 7*s+1 then 5*s+2 - 1*((7*s+1-x)) else
      if x = 6*s+6 then 10*s+10 else
      if x = 6*s+5 then 2*s+4 else
      if x = 6*s+4 then 8*s+6 else
      x
     else
      if x = 7*s+6 then 2*s+1 else
      if x = 7*s+2 then 7*s+3 else
      if x = 7*s+3 then 10*s+13 else
      if x = 7*s+4 then 8*s+7 else
      if x = 7*s+5 then 8*s+3 else
      x
    else
     if x < 8*s+6 then
      if 7*s+7 ≤ x ∧ x ≤ 8*s+1 then 5*s+7 + 1*((x-(7*s+7))) else
      if x = 8*s+2 then 6*s+6 else
      if x = 8*s+3 then 9*s+10 else
      if x = 8*s+4 then 8*s+5 else
      if x = 8*s+5 then 8*s+9 else
      x
     else
      if 8*s+11 ≤ x ∧ x ≤ 9*s+5 then 3*s-1 - 1*((9*s+5-x)) else
      if x = 8*s+10 then 2*s-4 else
      if x = 8*s+6 then 10*s+8 else
      if x = 8*s+7 then 9*s+7 else
      if x = 8*s+9 then 8*s+4 else
      x
   else
    if x < 10*s+9 then
     if x < 9*s+10 then
      if x = 9*s+8 then 10*s+7 else
      if x = 9*s+6 then 9*s+9 else
      if x = 9*s+9 then 6*s+3 else
      if x = 9*s+7 then 7*s+4 else
      x
     else
      if 9*s+11 ≤ x ∧ x ≤ 10*s+5 then 3*s+4 + 1*((x-(9*s+11))) else
      if x = 10*s+6 then 4 else
      if x = 10*s+7 then 5*s+3 else
      if x = 10*s+8 then 6*s+4 else
      if x = 9*s+10 then 7*s+5 else
      x
    else
     if x < 10*s+14 then
      if x = 10*s+10 then 8*s+2 else
      if x = 10*s+11 then 12*s+5 else
      if x = 10*s+12 then 2 else
      if x = 10*s+9 then 2*s-3 else
      if x = 10*s+13 then 7*s+2 else
      x
     else
      if 10*s+15 ≤ x ∧ x ≤ 12*s+3 ∧ (12*s+3-x)%2 = 0 then 9*s+11 + 1*((12*s+3-x)/2) else
      if 10*s+16 ≤ x ∧ x ≤ 12*s+4 ∧ (12*s+4-x)%2 = 0 then 7*s+7 + 1*((12*s+4-x)/2) else
      if x = 12*s+5 then 2*s+2 else
      if x = 10*s+14 then 12*s+6 else
      if x = 12*s+6 then 2*s-2 else
      x

lemma sg (s : ℕ) (hs : 6 ≤ s) : phi s (4*s+3) = 4*s+3 := by
  unfold phi
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 6 refine (if_neg (by omega)).trans ?_
  rfl

lemma l0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s-1 - 1*j) = 5 + 2*j ∧ phi s (5 + 2*j) = 9*s+5 - 1*j ∧ phi s (9*s+5 - 1*j) = 3*s-1 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s+4 + 1*j) = 12*s+3 - 2*j ∧ phi s (12*s+3 - 2*j) = 9*s+11 + 1*j ∧ phi s (9*s+11 + 1*j) = 3*s+4 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (5*s+7 + 1*j) = 12*s+4 - 2*j ∧ phi s (12*s+4 - 2*j) = 7*s+7 + 1*j ∧ phi s (7*s+7 + 1*j) = 5*s+7 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (5*s+2 - 1*j) = 6 + 2*j ∧ phi s (6 + 2*j) = 7*s+1 - 1*j ∧ phi s (7*s+1 - 1*j) = 5*s+2 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma c0 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s+7) = 2*s ∧ phi s (2*s) = 6*s+2 ∧ phi s (6*s+2) = 4*s+7 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c1 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s+2) = 6*s+6 ∧ phi s (6*s+6) = 10*s+10 ∧ phi s (10*s+10) = 8*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c2 (s : ℕ) (hs : 6 ≤ s) :
    phi s (12*s+5) = 2*s+2 ∧ phi s (2*s+2) = 10*s+11 ∧ phi s (10*s+11) = 12*s+5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c3 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4) = 2*s-1 ∧ phi s (2*s-1) = 10*s+6 ∧ phi s (10*s+6) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c4 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2) = 2*s-5 ∧ phi s (2*s-5) = 10*s+12 ∧ phi s (10*s+12) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c5 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3) = 10*s+9 ∧ phi s (10*s+9) = 2*s-3 ∧ phi s (2*s-3) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c6 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-4) = 2*s+3 ∧ phi s (2*s+3) = 8*s+10 ∧ phi s (8*s+10) = 2*s-4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c7 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-2) = 10*s+14 ∧ phi s (10*s+14) = 12*s+6 ∧ phi s (12*s+6) = 2*s-2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c8 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s+1) = 3*s+2 ∧ phi s (3*s+2) = 7*s+6 ∧ phi s (7*s+6) = 2*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c9 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s+4) = 4*s ∧ phi s (4*s) = 6*s+5 ∧ phi s (6*s+5) = 2*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c10 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s) = 4*s+5 ∧ phi s (4*s+5) = 5*s+4 ∧ phi s (5*s+4) = 3*s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c11 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+1) = 5*s+6 ∧ phi s (5*s+6) = 4*s+2 ∧ phi s (4*s+2) = 3*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c12 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+3) = 4*s+1 ∧ phi s (4*s+1) = 5*s+5 ∧ phi s (5*s+5) = 3*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c13 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s-1) = 4*s+4 ∧ phi s (4*s+4) = 4*s+6 ∧ phi s (4*s+6) = 4*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c14 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s+3) = 9*s+8 ∧ phi s (9*s+8) = 10*s+7 ∧ phi s (10*s+7) = 5*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c15 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s+3) = 9*s+6 ∧ phi s (9*s+6) = 9*s+9 ∧ phi s (9*s+9) = 6*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c16 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s+4) = 8*s+6 ∧ phi s (8*s+6) = 10*s+8 ∧ phi s (10*s+8) = 6*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c17 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+2) = 7*s+3 ∧ phi s (7*s+3) = 10*s+13 ∧ phi s (10*s+13) = 7*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c18 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+4) = 8*s+7 ∧ phi s (8*s+7) = 9*s+7 ∧ phi s (9*s+7) = 7*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c19 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+5) = 8*s+3 ∧ phi s (8*s+3) = 9*s+10 ∧ phi s (9*s+10) = 7*s+5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c20 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s+4) = 8*s+5 ∧ phi s (8*s+5) = 8*s+9 ∧ phi s (8*s+9) = 8*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

private def F (s x : ℕ) : Prop := inT (12*s+9) (4*s+1) (2) (phi s x) ∧ phi s (phi s (phi s x)) = x ∧ (x + phi s x + phi s (phi s x)) % (12*s+9) = 0

lemma cyc {s a b c : ℕ} (h : phi s a = b ∧ phi s b = c ∧ phi s c = a) (ha : inT (12*s+9) (4*s+1) (2) a) (hb : inT (12*s+9) (4*s+1) (2) b) (hc : inT (12*s+9) (4*s+1) (2) c)
    (hsum : a+b+c = 12*s+9 ∨ a+b+c = 2*(12*s+9)) : F s a ∧ F s b ∧ F s c := by
  obtain ⟨hab, hbc, hca⟩ := h
  have hm : (a+b+c) % (12*s+9) = 0 := by
    rcases hsum with h | h
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]
  unfold F
  refine ⟨?_, ?_, ?_⟩
  · rw [hab, hbc, hca]; exact ⟨hb, rfl, hm⟩
  · rw [hbc, hca, hab]; refine ⟨hc, rfl, ?_⟩
    rw [show b+c+a = a+b+c by omega]; exact hm
  · rw [hca, hab, hbc]; refine ⟨ha, rfl, ?_⟩
    rw [show c+a+b = a+b+c by omega]; exact hm

lemma fl0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s-1 - 1*j) ∧ F s (5 + 2*j) ∧ F s (9*s+5 - 1*j) :=
  cyc (l0 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s+4 + 1*j) ∧ F s (12*s+3 - 2*j) ∧ F s (9*s+11 + 1*j) :=
  cyc (l1 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (5*s+7 + 1*j) ∧ F s (12*s+4 - 2*j) ∧ F s (7*s+7 + 1*j) :=
  cyc (l2 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (5*s+2 - 1*j) ∧ F s (6 + 2*j) ∧ F s (7*s+1 - 1*j) :=
  cyc (l3 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc0 (s : ℕ) (hs : 6 ≤ s) : F s (4*s+7) ∧ F s (2*s) ∧ F s (6*s+2) :=
  cyc (c0 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc1 (s : ℕ) (hs : 6 ≤ s) : F s (8*s+2) ∧ F s (6*s+6) ∧ F s (10*s+10) :=
  cyc (c1 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc2 (s : ℕ) (hs : 6 ≤ s) : F s (12*s+5) ∧ F s (2*s+2) ∧ F s (10*s+11) :=
  cyc (c2 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc3 (s : ℕ) (hs : 6 ≤ s) : F s (4) ∧ F s (2*s-1) ∧ F s (10*s+6) :=
  cyc (c3 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc4 (s : ℕ) (hs : 6 ≤ s) : F s (2) ∧ F s (2*s-5) ∧ F s (10*s+12) :=
  cyc (c4 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc5 (s : ℕ) (hs : 6 ≤ s) : F s (3) ∧ F s (10*s+9) ∧ F s (2*s-3) :=
  cyc (c5 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc6 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-4) ∧ F s (2*s+3) ∧ F s (8*s+10) :=
  cyc (c6 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc7 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-2) ∧ F s (10*s+14) ∧ F s (12*s+6) :=
  cyc (c7 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc8 (s : ℕ) (hs : 6 ≤ s) : F s (2*s+1) ∧ F s (3*s+2) ∧ F s (7*s+6) :=
  cyc (c8 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc9 (s : ℕ) (hs : 6 ≤ s) : F s (2*s+4) ∧ F s (4*s) ∧ F s (6*s+5) :=
  cyc (c9 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc10 (s : ℕ) (hs : 6 ≤ s) : F s (3*s) ∧ F s (4*s+5) ∧ F s (5*s+4) :=
  cyc (c10 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc11 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+1) ∧ F s (5*s+6) ∧ F s (4*s+2) :=
  cyc (c11 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc12 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+3) ∧ F s (4*s+1) ∧ F s (5*s+5) :=
  cyc (c12 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc13 (s : ℕ) (hs : 6 ≤ s) : F s (4*s-1) ∧ F s (4*s+4) ∧ F s (4*s+6) :=
  cyc (c13 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc14 (s : ℕ) (hs : 6 ≤ s) : F s (5*s+3) ∧ F s (9*s+8) ∧ F s (10*s+7) :=
  cyc (c14 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc15 (s : ℕ) (hs : 6 ≤ s) : F s (6*s+3) ∧ F s (9*s+6) ∧ F s (9*s+9) :=
  cyc (c15 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc16 (s : ℕ) (hs : 6 ≤ s) : F s (6*s+4) ∧ F s (8*s+6) ∧ F s (10*s+8) :=
  cyc (c16 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc17 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+2) ∧ F s (7*s+3) ∧ F s (10*s+13) :=
  cyc (c17 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc18 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+4) ∧ F s (8*s+7) ∧ F s (9*s+7) :=
  cyc (c18 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc19 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+5) ∧ F s (8*s+3) ∧ F s (9*s+10) :=
  cyc (c19 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc20 (s : ℕ) (hs : 6 ≤ s) : F s (8*s+4) ∧ F s (8*s+5) ∧ F s (8*s+9) :=
  cyc (c20 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fs (s : ℕ) (hs : 6 ≤ s) : F s (4*s+3) := by
  unfold F
  rw [sg s hs, sg s hs, sg s hs]
  refine ⟨(by unfold inT; omega), rfl, ?_⟩
  rw [show 4*s+3 + (4*s+3) + (4*s+3) = 1*(12*s+9) by omega, Nat.mul_mod_left]

/-- Every label lies on a ladder or in the core. -/
lemma cov (s : ℕ) (hs : 6 ≤ s) (P : ℕ → Prop)
    (h0 : ∀ j, j < s-5 → P (3*s-1 - 1*j) ∧ P (5 + 2*j) ∧ P (9*s+5 - 1*j))
    (h1 : ∀ j, j < s-5 → P (3*s+4 + 1*j) ∧ P (12*s+3 - 2*j) ∧ P (9*s+11 + 1*j))
    (h2 : ∀ j, j < s-5 → P (5*s+7 + 1*j) ∧ P (12*s+4 - 2*j) ∧ P (7*s+7 + 1*j))
    (h3 : ∀ j, j < s-5 → P (5*s+2 - 1*j) ∧ P (6 + 2*j) ∧ P (7*s+1 - 1*j))
    (k0 : P (4*s+7)) (k1 : P (2*s)) (k2 : P (6*s+2)) (k3 : P (8*s+2)) (k4 : P (6*s+6)) (k5 : P (10*s+10)) (k6 : P (12*s+5)) (k7 : P (2*s+2)) (k8 : P (10*s+11)) (k9 : P (4)) (k10 : P (2*s-1)) (k11 : P (10*s+6)) (k12 : P (2)) (k13 : P (2*s-5)) (k14 : P (10*s+12)) (k15 : P (3)) (k16 : P (10*s+9)) (k17 : P (2*s-3)) (k18 : P (2*s-4)) (k19 : P (2*s+3)) (k20 : P (8*s+10)) (k21 : P (2*s-2)) (k22 : P (10*s+14)) (k23 : P (12*s+6)) (k24 : P (2*s+1)) (k25 : P (3*s+2)) (k26 : P (7*s+6)) (k27 : P (2*s+4)) (k28 : P (4*s)) (k29 : P (6*s+5)) (k30 : P (3*s)) (k31 : P (4*s+5)) (k32 : P (5*s+4)) (k33 : P (3*s+1)) (k34 : P (5*s+6)) (k35 : P (4*s+2)) (k36 : P (3*s+3)) (k37 : P (4*s+1)) (k38 : P (5*s+5)) (k39 : P (4*s-1)) (k40 : P (4*s+4)) (k41 : P (4*s+6)) (k42 : P (5*s+3)) (k43 : P (9*s+8)) (k44 : P (10*s+7)) (k45 : P (6*s+3)) (k46 : P (9*s+6)) (k47 : P (9*s+9)) (k48 : P (6*s+4)) (k49 : P (8*s+6)) (k50 : P (10*s+8)) (k51 : P (7*s+2)) (k52 : P (7*s+3)) (k53 : P (10*s+13)) (k54 : P (7*s+4)) (k55 : P (8*s+7)) (k56 : P (9*s+7)) (k57 : P (7*s+5)) (k58 : P (8*s+3)) (k59 : P (9*s+10)) (k60 : P (8*s+4)) (k61 : P (8*s+5)) (k62 : P (8*s+9)) (k63 : P (4*s+3)) (k64 : P (8*s+8)) (k65 : P (12*s+7))
    (x : ℕ) (hlo : 2 ≤ x) (hx : x + 2 ≤ 12*s+9) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 2*s-6) ∨ (2*s-6 ≤ x ∧ x < 2*s+5) ∨ (2*s+5 ≤ x ∧ x < 3*s) ∨ (3*s ≤ x ∧ x < 3*s+4) ∨ (3*s+4 ≤ x ∧ x < 4*s-1) ∨ (4*s-1 ≤ x ∧ x < 4*s+8) ∨ (4*s+8 ≤ x ∧ x < 5*s+3) ∨ (5*s+3 ≤ x ∧ x < 5*s+7) ∨ (5*s+7 ≤ x ∧ x < 6*s+2) ∨ (6*s+2 ≤ x ∧ x < 6*s+7) ∨ (6*s+7 ≤ x ∧ x < 7*s+2) ∨ (7*s+2 ≤ x ∧ x < 7*s+7) ∨ (7*s+7 ≤ x ∧ x < 8*s+2) ∨ (8*s+2 ≤ x ∧ x < 8*s+11) ∨ (8*s+11 ≤ x ∧ x < 9*s+6) ∨ (9*s+6 ≤ x ∧ x < 9*s+11) ∨ (9*s+11 ≤ x ∧ x < 10*s+6) ∨ (10*s+6 ≤ x ∧ x < 10*s+16) ∨ (10*s+16 ≤ x ∧ x < 12*s+4) ∨ (12*s+4 ≤ x ∧ x < 12*s+8) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
    · exact cst k12 e.symm
    · exact cst k15 e.symm
    · exact cst k9 e.symm
    · exact cst (h0 (0) (by omega)).2.1 (by omega)
  · rcases (show (x-(5))%2 = 0 ∨ (x-(5))%2 = 1 by omega) with hq | hq
    · exact cst (h0 ((x-(5))/2) (by omega)).2.1 (by omega)
    · exact cst (h3 ((x-(6))/2) (by omega)).2.1 (by omega)
  · rcases (show x = 2*s-6 ∨ x = 2*s-5 ∨ x = 2*s-4 ∨ x = 2*s-3 ∨ x = 2*s-2 ∨ x = 2*s-1 ∨ x = 2*s ∨ x = 2*s+1 ∨ x = 2*s+2 ∨ x = 2*s+3 ∨ x = 2*s+4 by omega) with e | e | e | e | e | e | e | e | e | e | e
    · exact cst (h3 (s-6) (by omega)).2.1 (by omega)
    · exact cst k13 e.symm
    · exact cst k18 e.symm
    · exact cst k17 e.symm
    · exact cst k21 e.symm
    · exact cst k10 e.symm
    · exact cst k1 e.symm
    · exact cst k24 e.symm
    · exact cst k7 e.symm
    · exact cst k19 e.symm
    · exact cst k27 e.symm
  · exact cst (h0 ((3*s-1-x)) (by omega)).1 (by omega)
  · rcases (show x = 3*s ∨ x = 3*s+1 ∨ x = 3*s+2 ∨ x = 3*s+3 by omega) with e | e | e | e
    · exact cst k30 e.symm
    · exact cst k33 e.symm
    · exact cst k25 e.symm
    · exact cst k36 e.symm
  · exact cst (h1 ((x-(3*s+4))) (by omega)).1 (by omega)
  · rcases (show x = 4*s-1 ∨ x = 4*s ∨ x = 4*s+1 ∨ x = 4*s+2 ∨ x = 4*s+3 ∨ x = 4*s+4 ∨ x = 4*s+5 ∨ x = 4*s+6 ∨ x = 4*s+7 by omega) with e | e | e | e | e | e | e | e | e
    · exact cst k39 e.symm
    · exact cst k28 e.symm
    · exact cst k37 e.symm
    · exact cst k35 e.symm
    · exact cst k63 e.symm
    · exact cst k40 e.symm
    · exact cst k31 e.symm
    · exact cst k41 e.symm
    · exact cst k0 e.symm
  · exact cst (h3 ((5*s+2-x)) (by omega)).1 (by omega)
  · rcases (show x = 5*s+3 ∨ x = 5*s+4 ∨ x = 5*s+5 ∨ x = 5*s+6 by omega) with e | e | e | e
    · exact cst k42 e.symm
    · exact cst k32 e.symm
    · exact cst k38 e.symm
    · exact cst k34 e.symm
  · exact cst (h2 ((x-(5*s+7))) (by omega)).1 (by omega)
  · rcases (show x = 6*s+2 ∨ x = 6*s+3 ∨ x = 6*s+4 ∨ x = 6*s+5 ∨ x = 6*s+6 by omega) with e | e | e | e | e
    · exact cst k2 e.symm
    · exact cst k45 e.symm
    · exact cst k48 e.symm
    · exact cst k29 e.symm
    · exact cst k4 e.symm
  · exact cst (h3 ((7*s+1-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 7*s+2 ∨ x = 7*s+3 ∨ x = 7*s+4 ∨ x = 7*s+5 ∨ x = 7*s+6 by omega) with e | e | e | e | e
    · exact cst k51 e.symm
    · exact cst k52 e.symm
    · exact cst k54 e.symm
    · exact cst k57 e.symm
    · exact cst k26 e.symm
  · exact cst (h2 ((x-(7*s+7))) (by omega)).2.2 (by omega)
  · rcases (show x = 8*s+2 ∨ x = 8*s+3 ∨ x = 8*s+4 ∨ x = 8*s+5 ∨ x = 8*s+6 ∨ x = 8*s+7 ∨ x = 8*s+8 ∨ x = 8*s+9 ∨ x = 8*s+10 by omega) with e | e | e | e | e | e | e | e | e
    · exact cst k3 e.symm
    · exact cst k58 e.symm
    · exact cst k60 e.symm
    · exact cst k61 e.symm
    · exact cst k49 e.symm
    · exact cst k55 e.symm
    · exact cst k64 e.symm
    · exact cst k62 e.symm
    · exact cst k20 e.symm
  · exact cst (h0 ((9*s+5-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 9*s+6 ∨ x = 9*s+7 ∨ x = 9*s+8 ∨ x = 9*s+9 ∨ x = 9*s+10 by omega) with e | e | e | e | e
    · exact cst k46 e.symm
    · exact cst k56 e.symm
    · exact cst k43 e.symm
    · exact cst k47 e.symm
    · exact cst k59 e.symm
  · exact cst (h1 ((x-(9*s+11))) (by omega)).2.2 (by omega)
  · rcases (show x = 10*s+6 ∨ x = 10*s+7 ∨ x = 10*s+8 ∨ x = 10*s+9 ∨ x = 10*s+10 ∨ x = 10*s+11 ∨ x = 10*s+12 ∨ x = 10*s+13 ∨ x = 10*s+14 ∨ x = 10*s+15 by omega) with e | e | e | e | e | e | e | e | e | e
    · exact cst k11 e.symm
    · exact cst k44 e.symm
    · exact cst k50 e.symm
    · exact cst k16 e.symm
    · exact cst k5 e.symm
    · exact cst k8 e.symm
    · exact cst k14 e.symm
    · exact cst k53 e.symm
    · exact cst k22 e.symm
    · exact cst (h1 (s-6) (by omega)).2.1 (by omega)
  · rcases (show (12*s+3-x)%2 = 0 ∨ (12*s+3-x)%2 = 1 by omega) with hq | hq
    · exact cst (h1 ((12*s+3-x)/2) (by omega)).2.1 (by omega)
    · exact cst (h2 ((12*s+4-x)/2) (by omega)).2.1 (by omega)
  · rcases (show x = 12*s+4 ∨ x = 12*s+5 ∨ x = 12*s+6 ∨ x = 12*s+7 by omega) with e | e | e | e
    · exact cst (h2 (0) (by omega)).2.1 (by omega)
    · exact cst k6 e.symm
    · exact cst k23 e.symm
    · exact cst k65 e.symm

lemma facts (s : ℕ) (hs : 6 ≤ s) (x : ℕ) (hx : inT (12*s+9) (4*s+1) (2) x) : F s x := by
  have key := cov s hs (fun x => inT (12*s+9) (4*s+1) (2) x → F s x)
    (fun j hj => ⟨fun _ => (fl0 s hs j hj).1, fun _ => (fl0 s hs j hj).2.1, fun _ => (fl0 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl1 s hs j hj).1, fun _ => (fl1 s hs j hj).2.1, fun _ => (fl1 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl2 s hs j hj).1, fun _ => (fl2 s hs j hj).2.1, fun _ => (fl2 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl3 s hs j hj).1, fun _ => (fl3 s hs j hj).2.1, fun _ => (fl3 s hs j hj).2.2⟩)
    (fun _ => (fc0 s hs).1)
    (fun _ => (fc0 s hs).2.1)
    (fun _ => (fc0 s hs).2.2)
    (fun _ => (fc1 s hs).1)
    (fun _ => (fc1 s hs).2.1)
    (fun _ => (fc1 s hs).2.2)
    (fun _ => (fc2 s hs).1)
    (fun _ => (fc2 s hs).2.1)
    (fun _ => (fc2 s hs).2.2)
    (fun _ => (fc3 s hs).1)
    (fun _ => (fc3 s hs).2.1)
    (fun _ => (fc3 s hs).2.2)
    (fun _ => (fc4 s hs).1)
    (fun _ => (fc4 s hs).2.1)
    (fun _ => (fc4 s hs).2.2)
    (fun _ => (fc5 s hs).1)
    (fun _ => (fc5 s hs).2.1)
    (fun _ => (fc5 s hs).2.2)
    (fun _ => (fc6 s hs).1)
    (fun _ => (fc6 s hs).2.1)
    (fun _ => (fc6 s hs).2.2)
    (fun _ => (fc7 s hs).1)
    (fun _ => (fc7 s hs).2.1)
    (fun _ => (fc7 s hs).2.2)
    (fun _ => (fc8 s hs).1)
    (fun _ => (fc8 s hs).2.1)
    (fun _ => (fc8 s hs).2.2)
    (fun _ => (fc9 s hs).1)
    (fun _ => (fc9 s hs).2.1)
    (fun _ => (fc9 s hs).2.2)
    (fun _ => (fc10 s hs).1)
    (fun _ => (fc10 s hs).2.1)
    (fun _ => (fc10 s hs).2.2)
    (fun _ => (fc11 s hs).1)
    (fun _ => (fc11 s hs).2.1)
    (fun _ => (fc11 s hs).2.2)
    (fun _ => (fc12 s hs).1)
    (fun _ => (fc12 s hs).2.1)
    (fun _ => (fc12 s hs).2.2)
    (fun _ => (fc13 s hs).1)
    (fun _ => (fc13 s hs).2.1)
    (fun _ => (fc13 s hs).2.2)
    (fun _ => (fc14 s hs).1)
    (fun _ => (fc14 s hs).2.1)
    (fun _ => (fc14 s hs).2.2)
    (fun _ => (fc15 s hs).1)
    (fun _ => (fc15 s hs).2.1)
    (fun _ => (fc15 s hs).2.2)
    (fun _ => (fc16 s hs).1)
    (fun _ => (fc16 s hs).2.1)
    (fun _ => (fc16 s hs).2.2)
    (fun _ => (fc17 s hs).1)
    (fun _ => (fc17 s hs).2.1)
    (fun _ => (fc17 s hs).2.2)
    (fun _ => (fc18 s hs).1)
    (fun _ => (fc18 s hs).2.1)
    (fun _ => (fc18 s hs).2.2)
    (fun _ => (fc19 s hs).1)
    (fun _ => (fc19 s hs).2.1)
    (fun _ => (fc19 s hs).2.2)
    (fun _ => (fc20 s hs).1)
    (fun _ => (fc20 s hs).2.1)
    (fun _ => (fc20 s hs).2.2)
    (fun _ => fs s hs)
    (fun h => absurd h (by unfold inT; omega))
    (fun h => absurd h (by unfold inT; omega))
  exact key x hx.1 hx.2.1 hx

theorem conn (s : ℕ) (hs : 6 ≤ s) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, inT (12*s+9) (4*s+1) (2) x → R (12*s+9 - x) (phi s x)) (a1 : R (4*s+1) (12*s+9 - (4*s+1))) (a2 : R (2) (12*s+9 - (2))) :
    R (4*s+1) (2) ∧ ∀ y, 2 ≤ y → y + 2 ≤ 12*s+9 → R (4*s+1) y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0 : ∀ j, j < s-5 → R (12*s+9-(3*s-1 - 1*j)) (5 + 2*j) ∧ R (12*s+9-(5 + 2*j)) (9*s+5 - 1*j) ∧ R (12*s+9-(9*s+5 - 1*j)) (3*s-1 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l0 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e1 : ∀ j, j < s-5 → R (12*s+9-(3*s+4 + 1*j)) (12*s+3 - 2*j) ∧ R (12*s+9-(12*s+3 - 2*j)) (9*s+11 + 1*j) ∧ R (12*s+9-(9*s+11 + 1*j)) (3*s+4 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l1 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e2 : ∀ j, j < s-5 → R (12*s+9-(5*s+7 + 1*j)) (12*s+4 - 2*j) ∧ R (12*s+9-(12*s+4 - 2*j)) (7*s+7 + 1*j) ∧ R (12*s+9-(7*s+7 + 1*j)) (5*s+7 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l2 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e3 : ∀ j, j < s-5 → R (12*s+9-(5*s+2 - 1*j)) (6 + 2*j) ∧ R (12*s+9-(6 + 2*j)) (7*s+1 - 1*j) ∧ R (12*s+9-(7*s+1 - 1*j)) (5*s+2 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l3 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have g00 : ∀ j, j + 1 < s-5 → R (3*s-1 - 1*(j+1)) (3*s-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s-1 - 1*(j+1)) (3*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s+4 + 1*(j+0)) (3*s-1 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg00 : ∀ j, j + 1 ≤ s-5 → R (3*s-1 - 1*(0)) (3*s-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g00 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g01 : ∀ j, j + 0 < s-6 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (7*s+7 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s+7 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg01 : ∀ j, j + 0 ≤ s-6 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g01 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g02 : ∀ j, j + 0 < s-6 → R (9*s+5 - 1*(j+0)) (9*s+5 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+5 - 1*(j+0)) (12*s+3 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s+3 - 2*(j+0)) (7*s+1 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s+1 - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg02 : ∀ j, j + 0 ≤ s-6 → R (9*s+5 - 1*(0)) (9*s+5 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g02 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g10 : ∀ j, j + 1 < s-5 → R (3*s+4 + 1*(j+1)) (3*s+4 + 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s+4 + 1*(j+1)) (3*s-1 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s-1 - 1*(j+1)) (3*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg10 : ∀ j, j + 1 ≤ s-5 → R (3*s+4 + 1*(0)) (3*s+4 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g10 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g11 : ∀ j, j + 0 < s-6 → R (12*s+3 - 2*(j+0)) (12*s+3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s+3 - 2*(j+0)) (7*s+1 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (7*s+1 - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+5 - 1*(j+1)) (12*s+3 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg11 : ∀ j, j + 0 ≤ s-6 → R (12*s+3 - 2*(0)) (12*s+3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g11 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g12 : ∀ j, j + 0 < s-6 → R (9*s+11 + 1*(j+0)) (9*s+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (7*s+7 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (7*s+7 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (6 + 2*(j+1)) (9*s+11 + 1*(j+1)) := cst (e1 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg12 : ∀ j, j + 0 ≤ s-6 → R (9*s+11 + 1*(0)) (9*s+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g12 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g20 : ∀ j, j + 1 < s-5 → R (5*s+7 + 1*(j+1)) (5*s+7 + 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s+7 + 1*(j+1)) (5*s+2 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s+2 - 1*(j+0)) (5*s+7 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg20 : ∀ j, j + 1 ≤ s-5 → R (5*s+7 + 1*(0)) (5*s+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g20 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g21 : ∀ j, j + 0 < s-6 → R (12*s+4 - 2*(j+0)) (12*s+4 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s+4 - 2*(j+0)) (9*s+5 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+5 - 1*(j+0)) (12*s+3 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s+3 - 2*(j+0)) (7*s+1 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s+1 - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg21 : ∀ j, j + 0 ≤ s-6 → R (12*s+4 - 2*(0)) (12*s+4 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g21 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g22 : ∀ j, j + 0 < s-6 → R (7*s+7 + 1*(j+0)) (7*s+7 + 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s+7 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (7*s+7 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg22 : ∀ j, j + 0 ≤ s-6 → R (7*s+7 + 1*(0)) (7*s+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g22 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g30 : ∀ j, j + 1 < s-5 → R (5*s+2 - 1*(j+1)) (5*s+2 - 1*(j+0)) := by
    intro j hj
    have w0 : R (5*s+2 - 1*(j+1)) (5*s+7 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (5*s+7 + 1*(j+1)) (5*s+2 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg30 : ∀ j, j + 1 ≤ s-5 → R (5*s+2 - 1*(0)) (5*s+2 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g30 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g31 : ∀ j, j + 0 < s-6 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (7*s+7 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (7*s+7 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg31 : ∀ j, j + 0 ≤ s-6 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g31 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g32 : ∀ j, j + 0 < s-6 → R (7*s+1 - 1*(j+0)) (7*s+1 - 1*(j+1)) := by
    intro j hj
    have w0 : R (7*s+1 - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+5 - 1*(j+1)) (12*s+3 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s+3 - 2*(j+1)) (7*s+1 - 1*(j+1)) := cst (e3 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg32 : ∀ j, j + 0 ≤ s-6 → R (7*s+1 - 1*(0)) (7*s+1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g32 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R (4*s+1) (4*s+1) := hR.refl _
  have n1 : R (4*s+1) (9*s+6) := tr n0 (hR.symm (cst (st (3*s+3) (by unfold inT; omega)) (by omega) (c12 s hs).1 : R (9*s+6) (4*s+1)))
  have n2 : R (4*s+1) (8*s+8) := tr n0 (cst a1 (by omega) (by omega) : R (4*s+1) (8*s+8))
  have n3 : R (4*s+1) (6*s+6) := tr n1 (hR.symm (cst (st (6*s+3) (by unfold inT; omega)) (by omega) (c15 s hs).1 : R (6*s+6) (9*s+6)))
  have n4 : R (4*s+1) (5*s+5) := tr n2 (cst (st (4*s+1) (by unfold inT; omega)) (by omega) (c12 s hs).2.1 : R (8*s+8) (5*s+5))
  have n5 : R (4*s+1) (4*s+7) := tr n3 (hR.symm (cst (st (8*s+2) (by unfold inT; omega)) (by omega) (c1 s hs).1 : R (4*s+7) (6*s+6)))
  have n6 : R (4*s+1) (8*s+7) := tr n4 (cst (st (7*s+4) (by unfold inT; omega)) (by omega) (c18 s hs).1 : R (5*s+5) (8*s+7))
  have n7 : R (4*s+1) (6*s+7) := tr n5 (hR.symm (cst (st (6*s+2) (by unfold inT; omega)) (by omega) (c0 s hs).2.2 : R (6*s+7) (4*s+7)))
  have n8 : R (4*s+1) (3*s+1) := tr n6 (cst (st (4*s+2) (by unfold inT; omega)) (by omega) (c11 s hs).2.2 : R (8*s+7) (3*s+1))
  have n9 : R (4*s+1) (7*s+1) := tr n7 (hR.symm (cst (Gg32 (s-6) (by omega)) (by omega) (by omega) : R (7*s+1) (6*s+7)))
  have n10 : R (4*s+1) (10*s+7) := tr n8 (cst (st (9*s+8) (by unfold inT; omega)) (by omega) (c14 s hs).2.1 : R (3*s+1) (10*s+7))
  have n11 : R (4*s+1) (12*s+3) := tr n9 (hR.symm (cst (e3 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s+3) (7*s+1)))
  have n12 : R (4*s+1) (10*s+11) := tr n10 (cst (st (2*s+2) (by unfold inT; omega)) (by omega) (c2 s hs).2.1 : R (10*s+7) (10*s+11))
  have n13 : R (4*s+1) (9*s+5) := tr n11 (hR.symm (cst (e1 (0) (by omega)).1 (by omega) (by omega) : R (9*s+5) (12*s+3)))
  have n14 : R (4*s+1) (10*s+14) := tr n12 (cst (st (2*s-2) (by unfold inT; omega)) (by omega) (c7 s hs).1 : R (10*s+11) (10*s+14))
  have n15 : R (4*s+1) (12*s+4) := tr n13 (hR.symm (cst (e0 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s+4) (9*s+5)))
  have n16 : R (4*s+1) (10*s+12) := tr n14 (cst (st (2*s-5) (by unfold inT; omega)) (by omega) (c4 s hs).2.1 : R (10*s+14) (10*s+12))
  have n17 : R (4*s+1) (7*s+2) := tr n15 (hR.symm (cst (e2 (0) (by omega)).1 (by omega) (by omega) : R (7*s+2) (12*s+4)))
  have n18 : R (4*s+1) (3) := tr n16 (cst (st (2*s-3) (by unfold inT; omega)) (by omega) (c5 s hs).2.2 : R (10*s+12) (3))
  have n19 : R (4*s+1) (2*s-4) := tr n17 (hR.symm (cst (st (10*s+13) (by unfold inT; omega)) (by omega) (c17 s hs).2.2 : R (2*s-4) (7*s+2)))
  have n20 : R (4*s+1) (2*s-2) := tr n18 (cst (st (12*s+6) (by unfold inT; omega)) (by omega) (c7 s hs).2.2 : R (3) (2*s-2))
  have n21 : R (4*s+1) (4*s-1) := tr n19 (hR.symm (cst (st (8*s+10) (by unfold inT; omega)) (by omega) (c6 s hs).2.2 : R (4*s-1) (2*s-4)))
  have n22 : R (4*s+1) (12*s+5) := tr n20 (cst (st (10*s+11) (by unfold inT; omega)) (by omega) (c2 s hs).2.2 : R (2*s-2) (12*s+5))
  have n23 : R (4*s+1) (8*s+3) := tr n21 (hR.symm (cst (st (4*s+6) (by unfold inT; omega)) (by omega) (c13 s hs).2.2 : R (8*s+3) (4*s-1)))
  have n24 : R (4*s+1) (2*s-1) := tr n22 (cst (st (4) (by unfold inT; omega)) (by omega) (c3 s hs).1 : R (12*s+5) (2*s-1))
  have n25 : R (4*s+1) (5*s+4) := tr n23 (hR.symm (cst (st (7*s+5) (by unfold inT; omega)) (by omega) (c19 s hs).1 : R (5*s+4) (8*s+3)))
  have n26 : R (4*s+1) (8*s+2) := tr n24 (cst (st (10*s+10) (by unfold inT; omega)) (by omega) (c1 s hs).2.2 : R (2*s-1) (8*s+2))
  have n27 : R (4*s+1) (8*s+4) := tr n25 (hR.symm (cst (st (4*s+5) (by unfold inT; omega)) (by omega) (c10 s hs).2.1 : R (8*s+4) (5*s+4)))
  have n28 : R (4*s+1) (2*s) := tr n26 (cst (st (4*s+7) (by unfold inT; omega)) (by omega) (c0 s hs).1 : R (8*s+2) (2*s))
  have n29 : R (4*s+1) (4*s) := tr n27 (hR.symm (cst (st (8*s+9) (by unfold inT; omega)) (by omega) (c20 s hs).2.2 : R (4*s) (8*s+4)))
  have n30 : R (4*s+1) (2*s-3) := tr n28 (cst (st (10*s+9) (by unfold inT; omega)) (by omega) (c5 s hs).2.1 : R (2*s) (2*s-3))
  have n31 : R (4*s+1) (10*s+5) := tr n29 (hR.symm (cst (st (2*s+4) (by unfold inT; omega)) (by omega) (c9 s hs).1 : R (10*s+5) (4*s)))
  have n32 : R (4*s+1) (2) := tr n30 (cst (st (10*s+12) (by unfold inT; omega)) (by omega) (c4 s hs).2.2 : R (2*s-3) (2))
  have n33 : R (4*s+1) (9*s+11) := tr n31 (hR.symm (cst (Gg12 (s-6) (by omega)) (by omega) (by omega) : R (9*s+11) (10*s+5)))
  have n34 : R (4*s+1) (12*s+7) := tr n32 (cst a2 (by omega) (by omega) : R (2) (12*s+7))
  have n35 : R (4*s+1) (6) := tr n33 (hR.symm (cst (e1 (0) (by omega)).2.1 (by omega) (by omega) : R (6) (9*s+11)))
  have n36 : R (4*s+1) (2*s-5) := tr n34 (cst (st (2) (by unfold inT; omega)) (by omega) (c4 s hs).1 : R (12*s+7) (2*s-5))
  have n37 : R (4*s+1) (7*s+7) := tr n35 (hR.symm (cst (e3 (0) (by omega)).1 (by omega) (by omega) : R (7*s+7) (6)))
  have n38 : R (4*s+1) (12*s+6) := tr n36 (cst (st (10*s+14) (by unfold inT; omega)) (by omega) (c7 s hs).2.1 : R (2*s-5) (12*s+6))
  have n39 : R (4*s+1) (5) := tr n37 (hR.symm (cst (e2 (0) (by omega)).2.1 (by omega) (by omega) : R (5) (7*s+7)))
  have n40 : R (4*s+1) (10*s+9) := tr n38 (cst (st (3) (by unfold inT; omega)) (by omega) (c5 s hs).1 : R (12*s+6) (10*s+9))
  have n41 : R (4*s+1) (9*s+10) := tr n39 (hR.symm (cst (e0 (0) (by omega)).1 (by omega) (by omega) : R (9*s+10) (5)))
  have n42 : R (4*s+1) (6*s+2) := tr n40 (cst (st (2*s) (by unfold inT; omega)) (by omega) (c0 s hs).2.1 : R (10*s+9) (6*s+2))
  have n43 : R (4*s+1) (4*s+6) := tr n41 (hR.symm (cst (st (8*s+3) (by unfold inT; omega)) (by omega) (c19 s hs).2.1 : R (4*s+6) (9*s+10)))
  have n44 : R (4*s+1) (4*s+8) := tr n42 (cst (e3 (s-6) (by omega)).2.2 (by omega) (by omega) : R (6*s+2) (4*s+8))
  have n45 : R (4*s+1) (8*s+5) := tr n43 (hR.symm (cst (st (4*s+4) (by unfold inT; omega)) (by omega) (c13 s hs).2.1 : R (8*s+5) (4*s+6)))
  have n46 : R (4*s+1) (5*s+2) := tr n44 (hR.symm (cst (Gg30 (s-6) (by omega)) (by omega) (by omega) : R (5*s+2) (4*s+8)))
  have n47 : R (4*s+1) (4*s+5) := tr n45 (hR.symm (cst (st (8*s+4) (by unfold inT; omega)) (by omega) (c20 s hs).1 : R (4*s+5) (8*s+5)))
  have n48 : R (4*s+1) (5*s+7) := tr n46 (cst (e2 (0) (by omega)).2.2 (by omega) (by omega) : R (5*s+2) (5*s+7))
  have n49 : R (4*s+1) (9*s+9) := tr n47 (hR.symm (cst (st (3*s) (by unfold inT; omega)) (by omega) (c10 s hs).1 : R (9*s+9) (4*s+5)))
  have n50 : R (4*s+1) (7*s+3) := tr n48 (cst (st (7*s+2) (by unfold inT; omega)) (by omega) (c17 s hs).1 : R (5*s+7) (7*s+3))
  have n51 : R (4*s+1) (3*s+3) := tr n49 (hR.symm (cst (st (9*s+6) (by unfold inT; omega)) (by omega) (c15 s hs).2.1 : R (3*s+3) (9*s+9)))
  have n52 : R (4*s+1) (4*s+2) := tr n50 (cst (st (5*s+6) (by unfold inT; omega)) (by omega) (c11 s hs).2.1 : R (7*s+3) (4*s+2))
  have n53 : R (4*s+1) (7*s+4) := tr n51 (hR.symm (cst (st (5*s+5) (by unfold inT; omega)) (by omega) (c12 s hs).2.2 : R (7*s+4) (3*s+3)))
  have n54 : R (4*s+1) (9*s+7) := tr n52 (cst (st (8*s+7) (by unfold inT; omega)) (by omega) (c18 s hs).2.1 : R (4*s+2) (9*s+7))
  have n55 : R (4*s+1) (3*s+2) := tr n53 (hR.symm (cst (st (9*s+7) (by unfold inT; omega)) (by omega) (c18 s hs).2.2 : R (3*s+2) (7*s+4)))
  have n56 : R (4*s+1) (7*s+6) := tr n54 (cst (st (3*s+2) (by unfold inT; omega)) (by omega) (c8 s hs).2.1 : R (9*s+7) (7*s+6))
  have n57 : R (4*s+1) (10*s+8) := tr n55 (hR.symm (cst (st (2*s+1) (by unfold inT; omega)) (by omega) (c8 s hs).1 : R (10*s+8) (3*s+2)))
  have n58 : R (4*s+1) (9*s+8) := tr n56 (cst (st (5*s+3) (by unfold inT; omega)) (by omega) (c14 s hs).1 : R (7*s+6) (9*s+8))
  have n59 : R (4*s+1) (4*s+3) := tr n57 (hR.symm (cst (st (8*s+6) (by unfold inT; omega)) (by omega) (c16 s hs).2.1 : R (4*s+3) (10*s+8)))
  have n60 : R (4*s+1) (5*s+6) := tr n58 (cst (st (3*s+1) (by unfold inT; omega)) (by omega) (c11 s hs).1 : R (9*s+8) (5*s+6))
  have n61 : R (4*s+1) (8*s+6) := tr n59 (hR.symm (cst (st (4*s+3) (by unfold inT; omega)) (by omega) (sg s hs) : R (8*s+6) (4*s+3)))
  have n62 : R (4*s+1) (10*s+13) := tr n60 (cst (st (7*s+3) (by unfold inT; omega)) (by omega) (c17 s hs).2.1 : R (5*s+6) (10*s+13))
  have n63 : R (4*s+1) (6*s+5) := tr n61 (hR.symm (cst (st (6*s+4) (by unfold inT; omega)) (by omega) (c16 s hs).1 : R (6*s+5) (8*s+6)))
  have n64 : R (4*s+1) (2*s+3) := tr n62 (cst (st (2*s-4) (by unfold inT; omega)) (by omega) (c6 s hs).1 : R (10*s+13) (2*s+3))
  have n65 : R (4*s+1) (8*s+9) := tr n63 (hR.symm (cst (st (4*s) (by unfold inT; omega)) (by omega) (c9 s hs).2.1 : R (8*s+9) (6*s+5)))
  have n66 : R (4*s+1) (4) := tr n64 (cst (st (10*s+6) (by unfold inT; omega)) (by omega) (c3 s hs).2.2 : R (2*s+3) (4))
  have n67 : R (4*s+1) (4*s+4) := tr n65 (hR.symm (cst (st (8*s+5) (by unfold inT; omega)) (by omega) (c20 s hs).2.1 : R (4*s+4) (8*s+9)))
  have n68 : R (4*s+1) (2*s+2) := tr n66 (cst (st (12*s+5) (by unfold inT; omega)) (by omega) (c2 s hs).1 : R (4) (2*s+2))
  have n69 : R (4*s+1) (8*s+10) := tr n67 (hR.symm (cst (st (4*s-1) (by unfold inT; omega)) (by omega) (c13 s hs).1 : R (8*s+10) (4*s+4)))
  have n70 : R (4*s+1) (5*s+3) := tr n68 (cst (st (10*s+7) (by unfold inT; omega)) (by omega) (c14 s hs).2.2 : R (2*s+2) (5*s+3))
  have n71 : R (4*s+1) (10*s+6) := tr n69 (hR.symm (cst (st (2*s+3) (by unfold inT; omega)) (by omega) (c6 s hs).2.1 : R (10*s+6) (8*s+10)))
  have n72 : R (4*s+1) (2*s+1) := tr n70 (cst (st (7*s+6) (by unfold inT; omega)) (by omega) (c8 s hs).2.2 : R (5*s+3) (2*s+1))
  have n73 : R (4*s+1) (10*s+10) := tr n71 (hR.symm (cst (st (2*s-1) (by unfold inT; omega)) (by omega) (c3 s hs).2.1 : R (10*s+10) (10*s+6)))
  have n74 : R (4*s+1) (6*s+4) := tr n72 (cst (st (10*s+8) (by unfold inT; omega)) (by omega) (c16 s hs).2.2 : R (2*s+1) (6*s+4))
  have n75 : R (4*s+1) (6*s+3) := tr n73 (hR.symm (cst (st (6*s+6) (by unfold inT; omega)) (by omega) (c1 s hs).2.1 : R (6*s+3) (10*s+10)))
  have n76 : R (4*s+1) (2*s+4) := tr n74 (cst (st (6*s+5) (by unfold inT; omega)) (by omega) (c9 s hs).2.2 : R (6*s+4) (2*s+4))
  have n77 : R (4*s+1) (3*s) := tr n75 (hR.symm (cst (st (9*s+9) (by unfold inT; omega)) (by omega) (c15 s hs).2.2 : R (3*s) (6*s+3)))
  have n78 : R (4*s+1) (4*s-2) := tr n76 (cst (e1 (s-6) (by omega)).2.2 (by omega) (by omega) : R (2*s+4) (4*s-2))
  have n79 : R (4*s+1) (7*s+5) := tr n77 (hR.symm (cst (st (5*s+4) (by unfold inT; omega)) (by omega) (c10 s hs).2.2 : R (7*s+5) (3*s)))
  have n80 : R (4*s+1) (3*s+4) := tr n78 (hR.symm (cst (Gg10 (s-6) (by omega)) (by omega) (by omega) : R (3*s+4) (4*s-2)))
  have n81 : R (4*s+1) (3*s-1) := tr n79 (hR.symm (cst (st (9*s+10) (by unfold inT; omega)) (by omega) (c19 s hs).2.2 : R (3*s-1) (7*s+5)))
  refine ⟨n32, ?_⟩
  intro y h2 hy
  have A00 : ∀ j, j < s-5 → R (4*s+1) (3*s-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n81 (cst (Gg00 (j-0) (by omega)) (by omega) (by omega))
  have A01 : ∀ j, j < s-5 → R (4*s+1) (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n39 (cst (Gg01 (j-0) (by omega)) (by omega) (by omega))
  have A02 : ∀ j, j < s-5 → R (4*s+1) (9*s+5 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n13 (cst (Gg02 (j-0) (by omega)) (by omega) (by omega))
  have A10 : ∀ j, j < s-5 → R (4*s+1) (3*s+4 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n80 (cst (Gg10 (j-0) (by omega)) (by omega) (by omega))
  have A11 : ∀ j, j < s-5 → R (4*s+1) (12*s+3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n11 (cst (Gg11 (j-0) (by omega)) (by omega) (by omega))
  have A12 : ∀ j, j < s-5 → R (4*s+1) (9*s+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n33 (cst (Gg12 (j-0) (by omega)) (by omega) (by omega))
  have A20 : ∀ j, j < s-5 → R (4*s+1) (5*s+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n48 (cst (Gg20 (j-0) (by omega)) (by omega) (by omega))
  have A21 : ∀ j, j < s-5 → R (4*s+1) (12*s+4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n15 (cst (Gg21 (j-0) (by omega)) (by omega) (by omega))
  have A22 : ∀ j, j < s-5 → R (4*s+1) (7*s+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n37 (cst (Gg22 (j-0) (by omega)) (by omega) (by omega))
  have A30 : ∀ j, j < s-5 → R (4*s+1) (5*s+2 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n46 (cst (Gg30 (j-0) (by omega)) (by omega) (by omega))
  have A31 : ∀ j, j < s-5 → R (4*s+1) (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n35 (cst (Gg31 (j-0) (by omega)) (by omega) (by omega))
  have A32 : ∀ j, j < s-5 → R (4*s+1) (7*s+1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n9 (cst (Gg32 (j-0) (by omega)) (by omega) (by omega))
  exact cov s hs (fun y => R (4*s+1) y)
    (fun j hj => ⟨A00 j hj, A01 j hj, A02 j hj⟩)
    (fun j hj => ⟨A10 j hj, A11 j hj, A12 j hj⟩)
    (fun j hj => ⟨A20 j hj, A21 j hj, A22 j hj⟩)
    (fun j hj => ⟨A30 j hj, A31 j hj, A32 j hj⟩)
    n5 n28 n42 n26 n3 n73 n22 n68 n12 n66 n24 n71 n32 n36 n16 n18 n40 n30 n19 n64 n69 n20 n14 n38 n72 n55 n56 n76 n29 n63 n77 n47 n25 n8 n60 n52 n51 n0 n4 n21 n67 n43 n70 n58 n10 n75 n1 n49 n74 n61 n57 n17 n50 n62 n53 n6 n54 n79 n23 n41 n27 n45 n65 n59 n2 n34 y h2 hy

theorem pins (s : ℕ) (hs : 6 ≤ s) : Pins (12*s+9) (4*s+1) (2) (phi s) (8*s+2) (4) (2*s) (2*s-1) (2*s-2) (2*s+2) (4*s) (4*s+1) (2*s-1) (4*s) where
  he := by unfold Ad; omega
  hf := by unfold Ad; omega
  Te := by unfold inT; omega
  Tf := by unfold inT; omega
  h1 := (show phi s (12*s+9-(8*s+2)) = 2*s by rw [show 12*s+9-(8*s+2) = 4*s+7 by omega]; exact (c0 s hs).1)
  h2 := by rw [(c1 s hs).1]; unfold Ad; omega
  h3 := by unfold Ad; omega
  h4 := by rw [(show phi s (12*s+9-(4)) = 2*s+2 by rw [show 12*s+9-(4) = 12*s+5 by omega]; exact (c2 s hs).1)]; unfold Ad; omega
  h5 := by rw [(c3 s hs).1]; unfold Ad; omega
  h6 := by unfold Ad; omega
  hP := by omega
  hQ := by omega
  hd := by omega
  lt := by omega
  dis := by omega

theorem good (s : ℕ) (hs : 6 ≤ s) (h3 : s % 3 ≠ 2) : Good (12*s+9) (4*s+1) (2) (phi s) where
  b1 := by omega
  b2 := by omega
  ne := by omega
  ns := by omega
  c1 := cop_small (4*s+1) (12*s+9) 3 1 6 (by omega) (by omega) (by omega) (by omega)
  c2 := cop_small (2) (12*s+9) 1 0 2 (by omega) (by omega) (by omega) (by omega)
  facts := facts s hs

end P11a

namespace P11b

private def phi (s x : ℕ) : ℕ :=
  if x < 6*s+5 then
   if x < 3*s+3 then
    if x < 2*s then
     if x < 2*s-5 then
      if 5 ≤ x ∧ x ≤ 2*s-7 ∧ (x-(5))%2 = 0 then 9*s+5 - 1*((x-(5))/2) else
      if 6 ≤ x ∧ x ≤ 2*s-6 ∧ (x-(6))%2 = 0 then 5*s - 1*((x-(6))/2) else
      if x = 4 then 6*s+3 else
      if x = 3 then 2*s-5 else
      x
     else
      if x = 2*s-2 then 2*s+1 else
      if x = 2*s-5 then 10*s+11 else
      if x = 2*s-4 then 2*s+4 else
      if x = 2*s-3 then 10*s+14 else
      if x = 2*s-1 then 10*s+13 else
      x
    else
     if x < 2*s+4 then
      if x = 2*s+1 then 8*s+10 else
      if x = 2*s then 6*s+7 else
      if x = 2*s+2 then 3*s else
      if x = 2*s+3 then 6*s+6 else
      x
     else
      if 2*s+5 ≤ x ∧ x ≤ 3*s-1 then 5 + 2*((3*s-1-x)) else
      if x = 2*s+4 then 8*s+9 else
      if x = 3*s then 7*s+7 else
      if x = 3*s+1 then 4*s+4 else
      if x = 3*s+2 then 4*s+5 else
      x
   else
    if x < 5*s+1 then
     if x < 4*s+1 then
      if 3*s+4 ≤ x ∧ x ≤ 4*s-2 then 12*s+3 - 2*((x-(3*s+4))) else
      if x = 4*s-1 then 10*s+7 else
      if x = 4*s then 2*s+3 else
      if x = 3*s+3 then 4*s+1 else
      x
     else
      if 4*s+6 ≤ x ∧ x ≤ 5*s then 7*s+3 - 1*((5*s-x)) else
      if x = 4*s+2 then 2*s else
      if x = 4*s+4 then 5*s+4 else
      if x = 4*s+5 then 5*s+2 else
      if x = 4*s+1 then 5*s+5 else
      x
    else
     if x < 5*s+6 then
      if x = 5*s+4 then 3*s+1 else
      if x = 5*s+2 then 3*s+2 else
      if x = 5*s+5 then 3*s+3 else
      if x = 5*s+1 then 10*s+10 else
      if x = 5*s+3 then 9*s+6 else
      x
     else
      if 5*s+6 ≤ x ∧ x ≤ 6*s then 7*s+8 + 1*((x-(5*s+6))) else
      if x = 6*s+3 then 6*s+2 else
      if x = 6*s+2 then 4 else
      if x = 6*s+1 then 9*s+8 else
      if x = 6*s+4 then 8*s+8 else
      x
  else
   if x < 9*s+7 then
    if x < 7*s+8 then
     if x < 6*s+9 then
      if x = 6*s+8 then 6*s+5 else
      if x = 6*s+5 then 12*s+5 else
      if x = 6*s+7 then 4*s+2 else
      if x = 6*s+6 then 4*s else
      x
     else
      if 6*s+9 ≤ x ∧ x ≤ 7*s+3 then 6 + 2*((7*s+3-x)) else
      if x = 7*s+7 then 2*s+2 else
      if x = 7*s+4 then 7*s+6 else
      if x = 7*s+6 then 10*s+8 else
      if x = 7*s+5 then 8*s+3 else
      x
    else
     if x < 8*s+8 then
      if 7*s+8 ≤ x ∧ x ≤ 8*s+2 then 12*s+4 - 2*((x-(7*s+8))) else
      if x = 8*s+3 then 9*s+10 else
      if x = 8*s+5 then 8*s+6 else
      if x = 8*s+6 then 8*s+7 else
      if x = 8*s+7 then 8*s+5 else
      x
     else
      if 8*s+11 ≤ x ∧ x ≤ 9*s+5 then 3*s-1 - 1*((9*s+5-x)) else
      if x = 8*s+10 then 2*s-2 else
      if x = 8*s+9 then 2*s-4 else
      if x = 9*s+6 then 10*s+9 else
      if x = 8*s+8 then 10*s+6 else
      x
   else
    if x < 10*s+10 then
     if x < 9*s+11 then
      if x = 9*s+7 then 5*s+1 else
      if x = 9*s+8 then 9*s+9 else
      if x = 9*s+9 then 6*s+1 else
      if x = 9*s+10 then 7*s+5 else
      x
     else
      if 9*s+11 ≤ x ∧ x ≤ 10*s+5 then 3*s+4 + 1*((x-(9*s+11))) else
      if x = 10*s+7 then 10*s+12 else
      if x = 10*s+9 then 5*s+3 else
      if x = 10*s+6 then 6*s+4 else
      if x = 10*s+8 then 7*s+4 else
      x
    else
     if x < 10*s+15 then
      if x = 10*s+12 then 4*s-1 else
      if x = 10*s+11 then 3 else
      if x = 10*s+14 then 12*s+7 else
      if x = 10*s+13 then 12*s+6 else
      if x = 10*s+10 then 9*s+7 else
      x
     else
      if 10*s+15 ≤ x ∧ x ≤ 12*s+3 ∧ (12*s+3-x)%2 = 0 then 9*s+11 + 1*((12*s+3-x)/2) else
      if 10*s+16 ≤ x ∧ x ≤ 12*s+4 ∧ (12*s+4-x)%2 = 0 then 5*s+6 + 1*((12*s+4-x)/2) else
      if x = 12*s+5 then 6*s+8 else
      if x = 12*s+7 then 2*s-3 else
      if x = 12*s+6 then 2*s-1 else
      x

lemma sg (s : ℕ) (hs : 6 ≤ s) : phi s (4*s+3) = 4*s+3 := by
  unfold phi
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 1 refine (if_neg (by omega)).trans ?_
  iterate 1 refine (if_pos (by omega)).trans ?_
  iterate 6 refine (if_neg (by omega)).trans ?_
  rfl

lemma l0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s-1 - 1*j) = 5 + 2*j ∧ phi s (5 + 2*j) = 9*s+5 - 1*j ∧ phi s (9*s+5 - 1*j) = 3*s-1 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (3*s+4 + 1*j) = 12*s+3 - 2*j ∧ phi s (12*s+3 - 2*j) = 9*s+11 + 1*j ∧ phi s (9*s+11 + 1*j) = 3*s+4 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (7*s+8 + 1*j) = 12*s+4 - 2*j ∧ phi s (12*s+4 - 2*j) = 5*s+6 + 1*j ∧ phi s (5*s+6 + 1*j) = 7*s+8 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) :
    phi s (7*s+3 - 1*j) = 6 + 2*j ∧ phi s (6 + 2*j) = 5*s - 1*j ∧ phi s (5*s - 1*j) = 7*s+3 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma c0 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4*s-1) = 10*s+7 ∧ phi s (10*s+7) = 10*s+12 ∧ phi s (10*s+12) = 4*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c1 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s+10) = 2*s-2 ∧ phi s (2*s-2) = 2*s+1 ∧ phi s (2*s+1) = 8*s+10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c2 (s : ℕ) (hs : 6 ≤ s) :
    phi s (4) = 6*s+3 ∧ phi s (6*s+3) = 6*s+2 ∧ phi s (6*s+2) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c3 (s : ℕ) (hs : 6 ≤ s) :
    phi s (12*s+5) = 6*s+8 ∧ phi s (6*s+8) = 6*s+5 ∧ phi s (6*s+5) = 12*s+5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c4 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3) = 2*s-5 ∧ phi s (2*s-5) = 10*s+11 ∧ phi s (10*s+11) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c5 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-4) = 2*s+4 ∧ phi s (2*s+4) = 8*s+9 ∧ phi s (8*s+9) = 2*s-4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c6 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-3) = 10*s+14 ∧ phi s (10*s+14) = 12*s+7 ∧ phi s (12*s+7) = 2*s-3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c7 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s-1) = 10*s+13 ∧ phi s (10*s+13) = 12*s+6 ∧ phi s (12*s+6) = 2*s-1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c8 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s) = 6*s+7 ∧ phi s (6*s+7) = 4*s+2 ∧ phi s (4*s+2) = 2*s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c9 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s+2) = 3*s ∧ phi s (3*s) = 7*s+7 ∧ phi s (7*s+7) = 2*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c10 (s : ℕ) (hs : 6 ≤ s) :
    phi s (2*s+3) = 6*s+6 ∧ phi s (6*s+6) = 4*s ∧ phi s (4*s) = 2*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c11 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+1) = 4*s+4 ∧ phi s (4*s+4) = 5*s+4 ∧ phi s (5*s+4) = 3*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c12 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+2) = 4*s+5 ∧ phi s (4*s+5) = 5*s+2 ∧ phi s (5*s+2) = 3*s+2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c13 (s : ℕ) (hs : 6 ≤ s) :
    phi s (3*s+3) = 4*s+1 ∧ phi s (4*s+1) = 5*s+5 ∧ phi s (5*s+5) = 3*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c14 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s+1) = 10*s+10 ∧ phi s (10*s+10) = 9*s+7 ∧ phi s (9*s+7) = 5*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma c15 (s : ℕ) (hs : 6 ≤ s) :
    phi s (5*s+3) = 9*s+6 ∧ phi s (9*s+6) = 10*s+9 ∧ phi s (10*s+9) = 5*s+3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c16 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s+1) = 9*s+8 ∧ phi s (9*s+8) = 9*s+9 ∧ phi s (9*s+9) = 6*s+1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c17 (s : ℕ) (hs : 6 ≤ s) :
    phi s (6*s+4) = 8*s+8 ∧ phi s (8*s+8) = 10*s+6 ∧ phi s (10*s+6) = 6*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c18 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+4) = 7*s+6 ∧ phi s (7*s+6) = 10*s+8 ∧ phi s (10*s+8) = 7*s+4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c19 (s : ℕ) (hs : 6 ≤ s) :
    phi s (7*s+5) = 8*s+3 ∧ phi s (8*s+3) = 9*s+10 ∧ phi s (9*s+10) = 7*s+5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma c20 (s : ℕ) (hs : 6 ≤ s) :
    phi s (8*s+5) = 8*s+6 ∧ phi s (8*s+6) = 8*s+7 ∧ phi s (8*s+7) = 8*s+5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · unfold phi
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

private def F (s x : ℕ) : Prop := inT (12*s+9) (4*s+5) (12*s+7) (phi s x) ∧ phi s (phi s (phi s x)) = x ∧ (x + phi s x + phi s (phi s x)) % (12*s+9) = 0

lemma cyc {s a b c : ℕ} (h : phi s a = b ∧ phi s b = c ∧ phi s c = a) (ha : inT (12*s+9) (4*s+5) (12*s+7) a) (hb : inT (12*s+9) (4*s+5) (12*s+7) b) (hc : inT (12*s+9) (4*s+5) (12*s+7) c)
    (hsum : a+b+c = 12*s+9 ∨ a+b+c = 2*(12*s+9)) : F s a ∧ F s b ∧ F s c := by
  obtain ⟨hab, hbc, hca⟩ := h
  have hm : (a+b+c) % (12*s+9) = 0 := by
    rcases hsum with h | h
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]
  unfold F
  refine ⟨?_, ?_, ?_⟩
  · rw [hab, hbc, hca]; exact ⟨hb, rfl, hm⟩
  · rw [hbc, hca, hab]; refine ⟨hc, rfl, ?_⟩
    rw [show b+c+a = a+b+c by omega]; exact hm
  · rw [hca, hab, hbc]; refine ⟨ha, rfl, ?_⟩
    rw [show c+a+b = a+b+c by omega]; exact hm

lemma fl0 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s-1 - 1*j) ∧ F s (5 + 2*j) ∧ F s (9*s+5 - 1*j) :=
  cyc (l0 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl1 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (3*s+4 + 1*j) ∧ F s (12*s+3 - 2*j) ∧ F s (9*s+11 + 1*j) :=
  cyc (l1 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl2 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (7*s+8 + 1*j) ∧ F s (12*s+4 - 2*j) ∧ F s (5*s+6 + 1*j) :=
  cyc (l2 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fl3 (s : ℕ) (hs : 6 ≤ s) (j : ℕ) (hj : j < s-5) : F s (7*s+3 - 1*j) ∧ F s (6 + 2*j) ∧ F s (5*s - 1*j) :=
  cyc (l3 s hs j hj) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc0 (s : ℕ) (hs : 6 ≤ s) : F s (4*s-1) ∧ F s (10*s+7) ∧ F s (10*s+12) :=
  cyc (c0 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc1 (s : ℕ) (hs : 6 ≤ s) : F s (8*s+10) ∧ F s (2*s-2) ∧ F s (2*s+1) :=
  cyc (c1 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc2 (s : ℕ) (hs : 6 ≤ s) : F s (4) ∧ F s (6*s+3) ∧ F s (6*s+2) :=
  cyc (c2 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc3 (s : ℕ) (hs : 6 ≤ s) : F s (12*s+5) ∧ F s (6*s+8) ∧ F s (6*s+5) :=
  cyc (c3 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc4 (s : ℕ) (hs : 6 ≤ s) : F s (3) ∧ F s (2*s-5) ∧ F s (10*s+11) :=
  cyc (c4 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc5 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-4) ∧ F s (2*s+4) ∧ F s (8*s+9) :=
  cyc (c5 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc6 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-3) ∧ F s (10*s+14) ∧ F s (12*s+7) :=
  cyc (c6 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc7 (s : ℕ) (hs : 6 ≤ s) : F s (2*s-1) ∧ F s (10*s+13) ∧ F s (12*s+6) :=
  cyc (c7 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc8 (s : ℕ) (hs : 6 ≤ s) : F s (2*s) ∧ F s (6*s+7) ∧ F s (4*s+2) :=
  cyc (c8 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc9 (s : ℕ) (hs : 6 ≤ s) : F s (2*s+2) ∧ F s (3*s) ∧ F s (7*s+7) :=
  cyc (c9 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc10 (s : ℕ) (hs : 6 ≤ s) : F s (2*s+3) ∧ F s (6*s+6) ∧ F s (4*s) :=
  cyc (c10 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc11 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+1) ∧ F s (4*s+4) ∧ F s (5*s+4) :=
  cyc (c11 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc12 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+2) ∧ F s (4*s+5) ∧ F s (5*s+2) :=
  cyc (c12 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc13 (s : ℕ) (hs : 6 ≤ s) : F s (3*s+3) ∧ F s (4*s+1) ∧ F s (5*s+5) :=
  cyc (c13 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc14 (s : ℕ) (hs : 6 ≤ s) : F s (5*s+1) ∧ F s (10*s+10) ∧ F s (9*s+7) :=
  cyc (c14 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc15 (s : ℕ) (hs : 6 ≤ s) : F s (5*s+3) ∧ F s (9*s+6) ∧ F s (10*s+9) :=
  cyc (c15 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc16 (s : ℕ) (hs : 6 ≤ s) : F s (6*s+1) ∧ F s (9*s+8) ∧ F s (9*s+9) :=
  cyc (c16 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc17 (s : ℕ) (hs : 6 ≤ s) : F s (6*s+4) ∧ F s (8*s+8) ∧ F s (10*s+6) :=
  cyc (c17 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc18 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+4) ∧ F s (7*s+6) ∧ F s (10*s+8) :=
  cyc (c18 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc19 (s : ℕ) (hs : 6 ≤ s) : F s (7*s+5) ∧ F s (8*s+3) ∧ F s (9*s+10) :=
  cyc (c19 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fc20 (s : ℕ) (hs : 6 ≤ s) : F s (8*s+5) ∧ F s (8*s+6) ∧ F s (8*s+7) :=
  cyc (c20 s hs) (by unfold inT; omega) (by unfold inT; omega) (by unfold inT; omega) (by omega)

lemma fs (s : ℕ) (hs : 6 ≤ s) : F s (4*s+3) := by
  unfold F
  rw [sg s hs, sg s hs, sg s hs]
  refine ⟨(by unfold inT; omega), rfl, ?_⟩
  rw [show 4*s+3 + (4*s+3) + (4*s+3) = 1*(12*s+9) by omega, Nat.mul_mod_left]

/-- Every label lies on a ladder or in the core. -/
lemma cov (s : ℕ) (hs : 6 ≤ s) (P : ℕ → Prop)
    (h0 : ∀ j, j < s-5 → P (3*s-1 - 1*j) ∧ P (5 + 2*j) ∧ P (9*s+5 - 1*j))
    (h1 : ∀ j, j < s-5 → P (3*s+4 + 1*j) ∧ P (12*s+3 - 2*j) ∧ P (9*s+11 + 1*j))
    (h2 : ∀ j, j < s-5 → P (7*s+8 + 1*j) ∧ P (12*s+4 - 2*j) ∧ P (5*s+6 + 1*j))
    (h3 : ∀ j, j < s-5 → P (7*s+3 - 1*j) ∧ P (6 + 2*j) ∧ P (5*s - 1*j))
    (k0 : P (4*s-1)) (k1 : P (10*s+7)) (k2 : P (10*s+12)) (k3 : P (8*s+10)) (k4 : P (2*s-2)) (k5 : P (2*s+1)) (k6 : P (4)) (k7 : P (6*s+3)) (k8 : P (6*s+2)) (k9 : P (12*s+5)) (k10 : P (6*s+8)) (k11 : P (6*s+5)) (k12 : P (3)) (k13 : P (2*s-5)) (k14 : P (10*s+11)) (k15 : P (2*s-4)) (k16 : P (2*s+4)) (k17 : P (8*s+9)) (k18 : P (2*s-3)) (k19 : P (10*s+14)) (k20 : P (12*s+7)) (k21 : P (2*s-1)) (k22 : P (10*s+13)) (k23 : P (12*s+6)) (k24 : P (2*s)) (k25 : P (6*s+7)) (k26 : P (4*s+2)) (k27 : P (2*s+2)) (k28 : P (3*s)) (k29 : P (7*s+7)) (k30 : P (2*s+3)) (k31 : P (6*s+6)) (k32 : P (4*s)) (k33 : P (3*s+1)) (k34 : P (4*s+4)) (k35 : P (5*s+4)) (k36 : P (3*s+2)) (k37 : P (4*s+5)) (k38 : P (5*s+2)) (k39 : P (3*s+3)) (k40 : P (4*s+1)) (k41 : P (5*s+5)) (k42 : P (5*s+1)) (k43 : P (10*s+10)) (k44 : P (9*s+7)) (k45 : P (5*s+3)) (k46 : P (9*s+6)) (k47 : P (10*s+9)) (k48 : P (6*s+1)) (k49 : P (9*s+8)) (k50 : P (9*s+9)) (k51 : P (6*s+4)) (k52 : P (8*s+8)) (k53 : P (10*s+6)) (k54 : P (7*s+4)) (k55 : P (7*s+6)) (k56 : P (10*s+8)) (k57 : P (7*s+5)) (k58 : P (8*s+3)) (k59 : P (9*s+10)) (k60 : P (8*s+5)) (k61 : P (8*s+6)) (k62 : P (8*s+7)) (k63 : P (4*s+3)) (k64 : P (8*s+4)) (k65 : P (2))
    (x : ℕ) (hlo : 2 ≤ x) (hx : x + 2 ≤ 12*s+9) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 2*s-6) ∨ (2*s-6 ≤ x ∧ x < 2*s+5) ∨ (2*s+5 ≤ x ∧ x < 3*s) ∨ (3*s ≤ x ∧ x < 3*s+4) ∨ (3*s+4 ≤ x ∧ x < 4*s-1) ∨ (4*s-1 ≤ x ∧ x < 4*s+6) ∨ (4*s+6 ≤ x ∧ x < 5*s+1) ∨ (5*s+1 ≤ x ∧ x < 5*s+6) ∨ (5*s+6 ≤ x ∧ x < 6*s+1) ∨ (6*s+1 ≤ x ∧ x < 6*s+9) ∨ (6*s+9 ≤ x ∧ x < 7*s+4) ∨ (7*s+4 ≤ x ∧ x < 7*s+8) ∨ (7*s+8 ≤ x ∧ x < 8*s+3) ∨ (8*s+3 ≤ x ∧ x < 8*s+11) ∨ (8*s+11 ≤ x ∧ x < 9*s+6) ∨ (9*s+6 ≤ x ∧ x < 9*s+11) ∨ (9*s+11 ≤ x ∧ x < 10*s+6) ∨ (10*s+6 ≤ x ∧ x < 10*s+16) ∨ (10*s+16 ≤ x ∧ x < 12*s+4) ∨ (12*s+4 ≤ x ∧ x < 12*s+8) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
    · exact cst k65 e.symm
    · exact cst k12 e.symm
    · exact cst k6 e.symm
    · exact cst (h0 (0) (by omega)).2.1 (by omega)
  · rcases (show (x-(5))%2 = 0 ∨ (x-(5))%2 = 1 by omega) with hq | hq
    · exact cst (h0 ((x-(5))/2) (by omega)).2.1 (by omega)
    · exact cst (h3 ((x-(6))/2) (by omega)).2.1 (by omega)
  · rcases (show x = 2*s-6 ∨ x = 2*s-5 ∨ x = 2*s-4 ∨ x = 2*s-3 ∨ x = 2*s-2 ∨ x = 2*s-1 ∨ x = 2*s ∨ x = 2*s+1 ∨ x = 2*s+2 ∨ x = 2*s+3 ∨ x = 2*s+4 by omega) with e | e | e | e | e | e | e | e | e | e | e
    · exact cst (h3 (s-6) (by omega)).2.1 (by omega)
    · exact cst k13 e.symm
    · exact cst k15 e.symm
    · exact cst k18 e.symm
    · exact cst k4 e.symm
    · exact cst k21 e.symm
    · exact cst k24 e.symm
    · exact cst k5 e.symm
    · exact cst k27 e.symm
    · exact cst k30 e.symm
    · exact cst k16 e.symm
  · exact cst (h0 ((3*s-1-x)) (by omega)).1 (by omega)
  · rcases (show x = 3*s ∨ x = 3*s+1 ∨ x = 3*s+2 ∨ x = 3*s+3 by omega) with e | e | e | e
    · exact cst k28 e.symm
    · exact cst k33 e.symm
    · exact cst k36 e.symm
    · exact cst k39 e.symm
  · exact cst (h1 ((x-(3*s+4))) (by omega)).1 (by omega)
  · rcases (show x = 4*s-1 ∨ x = 4*s ∨ x = 4*s+1 ∨ x = 4*s+2 ∨ x = 4*s+3 ∨ x = 4*s+4 ∨ x = 4*s+5 by omega) with e | e | e | e | e | e | e
    · exact cst k0 e.symm
    · exact cst k32 e.symm
    · exact cst k40 e.symm
    · exact cst k26 e.symm
    · exact cst k63 e.symm
    · exact cst k34 e.symm
    · exact cst k37 e.symm
  · exact cst (h3 ((5*s-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 5*s+1 ∨ x = 5*s+2 ∨ x = 5*s+3 ∨ x = 5*s+4 ∨ x = 5*s+5 by omega) with e | e | e | e | e
    · exact cst k42 e.symm
    · exact cst k38 e.symm
    · exact cst k45 e.symm
    · exact cst k35 e.symm
    · exact cst k41 e.symm
  · exact cst (h2 ((x-(5*s+6))) (by omega)).2.2 (by omega)
  · rcases (show x = 6*s+1 ∨ x = 6*s+2 ∨ x = 6*s+3 ∨ x = 6*s+4 ∨ x = 6*s+5 ∨ x = 6*s+6 ∨ x = 6*s+7 ∨ x = 6*s+8 by omega) with e | e | e | e | e | e | e | e
    · exact cst k48 e.symm
    · exact cst k8 e.symm
    · exact cst k7 e.symm
    · exact cst k51 e.symm
    · exact cst k11 e.symm
    · exact cst k31 e.symm
    · exact cst k25 e.symm
    · exact cst k10 e.symm
  · exact cst (h3 ((7*s+3-x)) (by omega)).1 (by omega)
  · rcases (show x = 7*s+4 ∨ x = 7*s+5 ∨ x = 7*s+6 ∨ x = 7*s+7 by omega) with e | e | e | e
    · exact cst k54 e.symm
    · exact cst k57 e.symm
    · exact cst k55 e.symm
    · exact cst k29 e.symm
  · exact cst (h2 ((x-(7*s+8))) (by omega)).1 (by omega)
  · rcases (show x = 8*s+3 ∨ x = 8*s+4 ∨ x = 8*s+5 ∨ x = 8*s+6 ∨ x = 8*s+7 ∨ x = 8*s+8 ∨ x = 8*s+9 ∨ x = 8*s+10 by omega) with e | e | e | e | e | e | e | e
    · exact cst k58 e.symm
    · exact cst k64 e.symm
    · exact cst k60 e.symm
    · exact cst k61 e.symm
    · exact cst k62 e.symm
    · exact cst k52 e.symm
    · exact cst k17 e.symm
    · exact cst k3 e.symm
  · exact cst (h0 ((9*s+5-x)) (by omega)).2.2 (by omega)
  · rcases (show x = 9*s+6 ∨ x = 9*s+7 ∨ x = 9*s+8 ∨ x = 9*s+9 ∨ x = 9*s+10 by omega) with e | e | e | e | e
    · exact cst k46 e.symm
    · exact cst k44 e.symm
    · exact cst k49 e.symm
    · exact cst k50 e.symm
    · exact cst k59 e.symm
  · exact cst (h1 ((x-(9*s+11))) (by omega)).2.2 (by omega)
  · rcases (show x = 10*s+6 ∨ x = 10*s+7 ∨ x = 10*s+8 ∨ x = 10*s+9 ∨ x = 10*s+10 ∨ x = 10*s+11 ∨ x = 10*s+12 ∨ x = 10*s+13 ∨ x = 10*s+14 ∨ x = 10*s+15 by omega) with e | e | e | e | e | e | e | e | e | e
    · exact cst k53 e.symm
    · exact cst k1 e.symm
    · exact cst k56 e.symm
    · exact cst k47 e.symm
    · exact cst k43 e.symm
    · exact cst k14 e.symm
    · exact cst k2 e.symm
    · exact cst k22 e.symm
    · exact cst k19 e.symm
    · exact cst (h1 (s-6) (by omega)).2.1 (by omega)
  · rcases (show (12*s+3-x)%2 = 0 ∨ (12*s+3-x)%2 = 1 by omega) with hq | hq
    · exact cst (h1 ((12*s+3-x)/2) (by omega)).2.1 (by omega)
    · exact cst (h2 ((12*s+4-x)/2) (by omega)).2.1 (by omega)
  · rcases (show x = 12*s+4 ∨ x = 12*s+5 ∨ x = 12*s+6 ∨ x = 12*s+7 by omega) with e | e | e | e
    · exact cst (h2 (0) (by omega)).2.1 (by omega)
    · exact cst k9 e.symm
    · exact cst k23 e.symm
    · exact cst k20 e.symm

lemma facts (s : ℕ) (hs : 6 ≤ s) (x : ℕ) (hx : inT (12*s+9) (4*s+5) (12*s+7) x) : F s x := by
  have key := cov s hs (fun x => inT (12*s+9) (4*s+5) (12*s+7) x → F s x)
    (fun j hj => ⟨fun _ => (fl0 s hs j hj).1, fun _ => (fl0 s hs j hj).2.1, fun _ => (fl0 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl1 s hs j hj).1, fun _ => (fl1 s hs j hj).2.1, fun _ => (fl1 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl2 s hs j hj).1, fun _ => (fl2 s hs j hj).2.1, fun _ => (fl2 s hs j hj).2.2⟩)
    (fun j hj => ⟨fun _ => (fl3 s hs j hj).1, fun _ => (fl3 s hs j hj).2.1, fun _ => (fl3 s hs j hj).2.2⟩)
    (fun _ => (fc0 s hs).1)
    (fun _ => (fc0 s hs).2.1)
    (fun _ => (fc0 s hs).2.2)
    (fun _ => (fc1 s hs).1)
    (fun _ => (fc1 s hs).2.1)
    (fun _ => (fc1 s hs).2.2)
    (fun _ => (fc2 s hs).1)
    (fun _ => (fc2 s hs).2.1)
    (fun _ => (fc2 s hs).2.2)
    (fun _ => (fc3 s hs).1)
    (fun _ => (fc3 s hs).2.1)
    (fun _ => (fc3 s hs).2.2)
    (fun _ => (fc4 s hs).1)
    (fun _ => (fc4 s hs).2.1)
    (fun _ => (fc4 s hs).2.2)
    (fun _ => (fc5 s hs).1)
    (fun _ => (fc5 s hs).2.1)
    (fun _ => (fc5 s hs).2.2)
    (fun _ => (fc6 s hs).1)
    (fun _ => (fc6 s hs).2.1)
    (fun _ => (fc6 s hs).2.2)
    (fun _ => (fc7 s hs).1)
    (fun _ => (fc7 s hs).2.1)
    (fun _ => (fc7 s hs).2.2)
    (fun _ => (fc8 s hs).1)
    (fun _ => (fc8 s hs).2.1)
    (fun _ => (fc8 s hs).2.2)
    (fun _ => (fc9 s hs).1)
    (fun _ => (fc9 s hs).2.1)
    (fun _ => (fc9 s hs).2.2)
    (fun _ => (fc10 s hs).1)
    (fun _ => (fc10 s hs).2.1)
    (fun _ => (fc10 s hs).2.2)
    (fun _ => (fc11 s hs).1)
    (fun _ => (fc11 s hs).2.1)
    (fun _ => (fc11 s hs).2.2)
    (fun _ => (fc12 s hs).1)
    (fun _ => (fc12 s hs).2.1)
    (fun _ => (fc12 s hs).2.2)
    (fun _ => (fc13 s hs).1)
    (fun _ => (fc13 s hs).2.1)
    (fun _ => (fc13 s hs).2.2)
    (fun _ => (fc14 s hs).1)
    (fun _ => (fc14 s hs).2.1)
    (fun _ => (fc14 s hs).2.2)
    (fun _ => (fc15 s hs).1)
    (fun _ => (fc15 s hs).2.1)
    (fun _ => (fc15 s hs).2.2)
    (fun _ => (fc16 s hs).1)
    (fun _ => (fc16 s hs).2.1)
    (fun _ => (fc16 s hs).2.2)
    (fun _ => (fc17 s hs).1)
    (fun _ => (fc17 s hs).2.1)
    (fun _ => (fc17 s hs).2.2)
    (fun _ => (fc18 s hs).1)
    (fun _ => (fc18 s hs).2.1)
    (fun _ => (fc18 s hs).2.2)
    (fun _ => (fc19 s hs).1)
    (fun _ => (fc19 s hs).2.1)
    (fun _ => (fc19 s hs).2.2)
    (fun _ => (fc20 s hs).1)
    (fun _ => (fc20 s hs).2.1)
    (fun _ => (fc20 s hs).2.2)
    (fun _ => fs s hs)
    (fun h => absurd h (by unfold inT; omega))
    (fun h => absurd h (by unfold inT; omega))
  exact key x hx.1 hx.2.1 hx

theorem conn (s : ℕ) (hs : 6 ≤ s) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, inT (12*s+9) (4*s+5) (12*s+7) x → R (12*s+9 - x) (phi s x)) (a1 : R (4*s+5) (12*s+9 - (4*s+5))) (a2 : R (12*s+7) (12*s+9 - (12*s+7))) :
    R (4*s+5) (12*s+7) ∧ ∀ y, 2 ≤ y → y + 2 ≤ 12*s+9 → R (4*s+5) y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0 : ∀ j, j < s-5 → R (12*s+9-(3*s-1 - 1*j)) (5 + 2*j) ∧ R (12*s+9-(5 + 2*j)) (9*s+5 - 1*j) ∧ R (12*s+9-(9*s+5 - 1*j)) (3*s-1 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l0 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e1 : ∀ j, j < s-5 → R (12*s+9-(3*s+4 + 1*j)) (12*s+3 - 2*j) ∧ R (12*s+9-(12*s+3 - 2*j)) (9*s+11 + 1*j) ∧ R (12*s+9-(9*s+11 + 1*j)) (3*s+4 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l1 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e2 : ∀ j, j < s-5 → R (12*s+9-(7*s+8 + 1*j)) (12*s+4 - 2*j) ∧ R (12*s+9-(12*s+4 - 2*j)) (5*s+6 + 1*j) ∧ R (12*s+9-(5*s+6 + 1*j)) (7*s+8 + 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l2 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have e3 : ∀ j, j < s-5 → R (12*s+9-(7*s+3 - 1*j)) (6 + 2*j) ∧ R (12*s+9-(6 + 2*j)) (5*s - 1*j) ∧ R (12*s+9-(5*s - 1*j)) (7*s+3 - 1*j) := by
    intro j hj
    obtain ⟨p0, p1, p2⟩ := l3 s hs j hj
    exact ⟨cst (st _ (by unfold inT; omega)) rfl p0, cst (st _ (by unfold inT; omega)) rfl p1, cst (st _ (by unfold inT; omega)) rfl p2⟩
  have g00 : ∀ j, j + 1 < s-5 → R (3*s-1 - 1*(j+1)) (3*s-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s-1 - 1*(j+1)) (3*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s+4 + 1*(j+0)) (3*s-1 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg00 : ∀ j, j + 1 ≤ s-5 → R (3*s-1 - 1*(0)) (3*s-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g00 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g01 : ∀ j, j + 0 < s-6 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (5*s+6 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (5*s+6 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg01 : ∀ j, j + 0 ≤ s-6 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g01 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g02 : ∀ j, j + 0 < s-6 → R (9*s+5 - 1*(j+0)) (9*s+5 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+5 - 1*(j+0)) (12*s+3 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s+3 - 2*(j+0)) (5*s - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (5*s - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg02 : ∀ j, j + 0 ≤ s-6 → R (9*s+5 - 1*(0)) (9*s+5 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g02 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g10 : ∀ j, j + 1 < s-5 → R (3*s+4 + 1*(j+1)) (3*s+4 + 1*(j+0)) := by
    intro j hj
    have w0 : R (3*s+4 + 1*(j+1)) (3*s-1 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (3*s-1 - 1*(j+1)) (3*s+4 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg10 : ∀ j, j + 1 ≤ s-5 → R (3*s+4 + 1*(0)) (3*s+4 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g10 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g11 : ∀ j, j + 0 < s-6 → R (12*s+3 - 2*(j+0)) (12*s+3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s+3 - 2*(j+0)) (5*s - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (5*s - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (9*s+5 - 1*(j+1)) (12*s+3 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg11 : ∀ j, j + 0 ≤ s-6 → R (12*s+3 - 2*(0)) (12*s+3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g11 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g12 : ∀ j, j + 0 < s-6 → R (9*s+11 + 1*(j+0)) (9*s+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (5*s+6 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (5*s+6 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (6 + 2*(j+1)) (9*s+11 + 1*(j+1)) := cst (e1 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg12 : ∀ j, j + 0 ≤ s-6 → R (9*s+11 + 1*(0)) (9*s+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g12 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g20 : ∀ j, j + 1 < s-5 → R (7*s+8 + 1*(j+1)) (7*s+8 + 1*(j+0)) := by
    intro j hj
    have w0 : R (7*s+8 + 1*(j+1)) (7*s+3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (7*s+3 - 1*(j+0)) (7*s+8 + 1*(j+0)) := cst (e2 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg20 : ∀ j, j + 1 ≤ s-5 → R (7*s+8 + 1*(0)) (7*s+8 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g20 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g21 : ∀ j, j + 0 < s-6 → R (12*s+4 - 2*(j+0)) (12*s+4 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*s+4 - 2*(j+0)) (9*s+5 - 1*(j+0)) := cst (e0 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+5 - 1*(j+0)) (12*s+3 - 2*(j+0)) := cst (e1 (j+0) (by omega)).1 (by omega) (by omega)
    have w2 : R (12*s+3 - 2*(j+0)) (5*s - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (5*s - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg21 : ∀ j, j + 0 ≤ s-6 → R (12*s+4 - 2*(0)) (12*s+4 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g21 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g22 : ∀ j, j + 0 < s-6 → R (5*s+6 + 1*(j+0)) (5*s+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (5*s+6 + 1*(j+0)) (6 + 2*(j+0)) := cst (e3 (j+0) (by omega)).1 (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (5*s+6 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg22 : ∀ j, j + 0 ≤ s-6 → R (5*s+6 + 1*(0)) (5*s+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g22 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g30 : ∀ j, j + 1 < s-5 → R (7*s+3 - 1*(j+1)) (7*s+3 - 1*(j+0)) := by
    intro j hj
    have w0 : R (7*s+3 - 1*(j+1)) (7*s+8 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.2 (by omega) (by omega)
    have w1 : R (7*s+8 + 1*(j+1)) (7*s+3 - 1*(j+0)) := cst (e3 (j+0) (by omega)).2.2 (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have Gg30 : ∀ j, j + 1 ≤ s-5 → R (7*s+3 - 1*(0)) (7*s+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g30 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g31 : ∀ j, j + 0 < s-6 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (9*s+11 + 1*(j+0)) := cst (e1 (j+0) (by omega)).2.1 (by omega) (by omega)
    have w1 : R (9*s+11 + 1*(j+0)) (5 + 2*(j+1)) := cst (e0 (j+1) (by omega)).1 (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (5*s+6 + 1*(j+1)) := cst (e2 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w3 : R (5*s+6 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3 (j+1) (by omega)).1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg31 : ∀ j, j + 0 ≤ s-6 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g31 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g32 : ∀ j, j + 0 < s-6 → R (5*s - 1*(j+0)) (5*s - 1*(j+1)) := by
    intro j hj
    have w0 : R (5*s - 1*(j+0)) (12*s+4 - 2*(j+1)) := cst (e2 (j+1) (by omega)).1 (by omega) (by omega)
    have w1 : R (12*s+4 - 2*(j+1)) (9*s+5 - 1*(j+1)) := cst (e0 (j+1) (by omega)).2.1 (by omega) (by omega)
    have w2 : R (9*s+5 - 1*(j+1)) (12*s+3 - 2*(j+1)) := cst (e1 (j+1) (by omega)).1 (by omega) (by omega)
    have w3 : R (12*s+3 - 2*(j+1)) (5*s - 1*(j+1)) := cst (e3 (j+1) (by omega)).2.1 (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have Gg32 : ∀ j, j + 0 ≤ s-6 → R (5*s - 1*(0)) (5*s - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g32 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R (4*s+5) (4*s+5) := hR.refl _
  have n1 : R (4*s+5) (9*s+7) := tr n0 (hR.symm (cst (st (3*s+2) (by unfold inT; omega)) (by omega) (c12 s hs).1 : R (9*s+7) (4*s+5)))
  have n2 : R (4*s+5) (8*s+4) := tr n0 (cst a1 (by omega) (by omega) : R (4*s+5) (8*s+4))
  have n3 : R (4*s+5) (2*s-1) := tr n1 (hR.symm (cst (st (10*s+10) (by unfold inT; omega)) (by omega) (c14 s hs).2.1 : R (2*s-1) (9*s+7)))
  have n4 : R (4*s+5) (5*s+2) := tr n2 (cst (st (4*s+5) (by unfold inT; omega)) (by omega) (c12 s hs).2.1 : R (8*s+4) (5*s+2))
  have n5 : R (4*s+5) (3) := tr n3 (hR.symm (cst (st (12*s+6) (by unfold inT; omega)) (by omega) (c7 s hs).2.2 : R (3) (2*s-1)))
  have n6 : R (4*s+5) (2*s+2) := tr n4 (cst (st (7*s+7) (by unfold inT; omega)) (by omega) (c9 s hs).2.2 : R (5*s+2) (2*s+2))
  have n7 : R (4*s+5) (2*s-2) := tr n5 (hR.symm (cst (st (10*s+11) (by unfold inT; omega)) (by omega) (c4 s hs).2.2 : R (2*s-2) (3)))
  have n8 : R (4*s+5) (10*s+12) := tr n6 (cst (st (10*s+7) (by unfold inT; omega)) (by omega) (c0 s hs).2.1 : R (2*s+2) (10*s+12))
  have n9 : R (4*s+5) (4*s-1) := tr n7 (hR.symm (cst (st (8*s+10) (by unfold inT; omega)) (by omega) (c1 s hs).1 : R (4*s-1) (2*s-2)))
  have n10 : R (4*s+5) (10*s+14) := tr n8 (cst (st (2*s-3) (by unfold inT; omega)) (by omega) (c6 s hs).1 : R (10*s+12) (10*s+14))
  have n11 : R (4*s+5) (2*s-3) := tr n9 (hR.symm (cst (st (10*s+12) (by unfold inT; omega)) (by omega) (c0 s hs).2.2 : R (2*s-3) (4*s-1)))
  have n12 : R (4*s+5) (10*s+11) := tr n10 (cst (st (2*s-5) (by unfold inT; omega)) (by omega) (c4 s hs).2.1 : R (10*s+14) (10*s+11))
  have n13 : R (4*s+5) (2) := tr n11 (hR.symm (cst (st (12*s+7) (by unfold inT; omega)) (by omega) (c6 s hs).2.2 : R (2) (2*s-3)))
  have n14 : R (4*s+5) (2*s+1) := tr n12 (cst (st (2*s-2) (by unfold inT; omega)) (by omega) (c1 s hs).2.1 : R (10*s+11) (2*s+1))
  have n15 : R (4*s+5) (12*s+7) := tr n13 (hR.symm (cst a2 (by omega) (by omega) : R (12*s+7) (2)))
  have n16 : R (4*s+5) (7*s+4) := tr n14 (cst (st (10*s+8) (by unfold inT; omega)) (by omega) (c18 s hs).2.2 : R (2*s+1) (7*s+4))
  have n17 : R (4*s+5) (2*s-5) := tr n15 (hR.symm (cst (st (10*s+14) (by unfold inT; omega)) (by omega) (c6 s hs).2.1 : R (2*s-5) (12*s+7)))
  have n18 : R (4*s+5) (3*s+3) := tr n16 (cst (st (5*s+5) (by unfold inT; omega)) (by omega) (c13 s hs).2.2 : R (7*s+4) (3*s+3))
  have n19 : R (4*s+5) (12*s+6) := tr n17 (hR.symm (cst (st (3) (by unfold inT; omega)) (by omega) (c4 s hs).1 : R (12*s+6) (2*s-5)))
  have n20 : R (4*s+5) (10*s+9) := tr n18 (cst (st (9*s+6) (by unfold inT; omega)) (by omega) (c15 s hs).2.1 : R (3*s+3) (10*s+9))
  have n21 : R (4*s+5) (2*s-4) := tr n19 (hR.symm (cst (st (10*s+13) (by unfold inT; omega)) (by omega) (c7 s hs).2.1 : R (2*s-4) (12*s+6)))
  have n22 : R (4*s+5) (6*s+7) := tr n20 (cst (st (2*s) (by unfold inT; omega)) (by omega) (c8 s hs).1 : R (10*s+9) (6*s+7))
  have n23 : R (4*s+5) (4*s) := tr n21 (hR.symm (cst (st (8*s+9) (by unfold inT; omega)) (by omega) (c5 s hs).2.2 : R (4*s) (2*s-4)))
  have n24 : R (4*s+5) (4) := tr n22 (cst (st (6*s+2) (by unfold inT; omega)) (by omega) (c2 s hs).2.2 : R (6*s+7) (4))
  have n25 : R (4*s+5) (6*s+3) := tr n23 (hR.symm (cst (st (6*s+6) (by unfold inT; omega)) (by omega) (c10 s hs).2.1 : R (6*s+3) (4*s)))
  have n26 : R (4*s+5) (6*s+8) := tr n24 (cst (st (12*s+5) (by unfold inT; omega)) (by omega) (c3 s hs).1 : R (4) (6*s+8))
  have n27 : R (4*s+5) (12*s+5) := tr n25 (hR.symm (cst (st (4) (by unfold inT; omega)) (by omega) (c2 s hs).1 : R (12*s+5) (6*s+3)))
  have n28 : R (4*s+5) (9*s+8) := tr n26 (cst (st (6*s+1) (by unfold inT; omega)) (by omega) (c16 s hs).1 : R (6*s+8) (9*s+8))
  have n29 : R (4*s+5) (6*s+4) := tr n27 (hR.symm (cst (st (6*s+5) (by unfold inT; omega)) (by omega) (c3 s hs).2.2 : R (6*s+4) (12*s+5)))
  have n30 : R (4*s+5) (4*s+4) := tr n28 (cst (st (3*s+1) (by unfold inT; omega)) (by omega) (c11 s hs).1 : R (9*s+8) (4*s+4))
  have n31 : R (4*s+5) (2*s+3) := tr n29 (hR.symm (cst (st (10*s+6) (by unfold inT; omega)) (by omega) (c17 s hs).2.2 : R (2*s+3) (6*s+4)))
  have n32 : R (4*s+5) (8*s+6) := tr n30 (cst (st (8*s+5) (by unfold inT; omega)) (by omega) (c20 s hs).1 : R (4*s+4) (8*s+6))
  have n33 : R (4*s+5) (8*s+9) := tr n31 (hR.symm (cst (st (4*s) (by unfold inT; omega)) (by omega) (c10 s hs).2.2 : R (8*s+9) (2*s+3)))
  have n34 : R (4*s+5) (4*s+3) := tr n32 (cst (st (4*s+3) (by unfold inT; omega)) (by omega) (sg s hs) : R (8*s+6) (4*s+3))
  have n35 : R (4*s+5) (10*s+5) := tr n33 (hR.symm (cst (st (2*s+4) (by unfold inT; omega)) (by omega) (c5 s hs).2.1 : R (10*s+5) (8*s+9)))
  have n36 : R (4*s+5) (8*s+7) := tr n34 (cst (st (8*s+6) (by unfold inT; omega)) (by omega) (c20 s hs).2.1 : R (4*s+3) (8*s+7))
  have n37 : R (4*s+5) (9*s+11) := tr n35 (hR.symm (cst (Gg12 (s-6) (by omega)) (by omega) (by omega) : R (9*s+11) (10*s+5)))
  have n38 : R (4*s+5) (2*s) := tr n36 (cst (st (4*s+2) (by unfold inT; omega)) (by omega) (c8 s hs).2.2 : R (8*s+7) (2*s))
  have n39 : R (4*s+5) (6) := tr n37 (hR.symm (cst (e1 (0) (by omega)).2.1 (by omega) (by omega) : R (6) (9*s+11)))
  have n40 : R (4*s+5) (5*s+3) := tr n38 (cst (st (10*s+9) (by unfold inT; omega)) (by omega) (c15 s hs).2.2 : R (2*s) (5*s+3))
  have n41 : R (4*s+5) (5*s+6) := tr n39 (hR.symm (cst (e3 (0) (by omega)).1 (by omega) (by omega) : R (5*s+6) (6)))
  have n42 : R (4*s+5) (10*s+8) := tr n40 (cst (st (7*s+6) (by unfold inT; omega)) (by omega) (c18 s hs).2.1 : R (5*s+3) (10*s+8))
  have n43 : R (4*s+5) (5) := tr n41 (hR.symm (cst (e2 (0) (by omega)).2.1 (by omega) (by omega) : R (5) (5*s+6)))
  have n44 : R (4*s+5) (8*s+10) := tr n42 (cst (st (2*s+1) (by unfold inT; omega)) (by omega) (c1 s hs).2.2 : R (10*s+8) (8*s+10))
  have n45 : R (4*s+5) (9*s+10) := tr n43 (hR.symm (cst (e0 (0) (by omega)).1 (by omega) (by omega) : R (9*s+10) (5)))
  have n46 : R (4*s+5) (10*s+7) := tr n44 (cst (st (4*s-1) (by unfold inT; omega)) (by omega) (c0 s hs).1 : R (8*s+10) (10*s+7))
  have n47 : R (4*s+5) (4*s+6) := tr n45 (hR.symm (cst (st (8*s+3) (by unfold inT; omega)) (by omega) (c19 s hs).2.1 : R (4*s+6) (9*s+10)))
  have n48 : R (4*s+5) (3*s) := tr n46 (cst (st (2*s+2) (by unfold inT; omega)) (by omega) (c9 s hs).1 : R (10*s+7) (3*s))
  have n49 : R (4*s+5) (5*s) := tr n47 (hR.symm (cst (Gg32 (s-6) (by omega)) (by omega) (by omega) : R (5*s) (4*s+6)))
  have n50 : R (4*s+5) (6*s+1) := tr n48 (cst (st (9*s+9) (by unfold inT; omega)) (by omega) (c16 s hs).2.2 : R (3*s) (6*s+1))
  have n51 : R (4*s+5) (12*s+3) := tr n49 (hR.symm (cst (e3 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s+3) (5*s)))
  have n52 : R (4*s+5) (6*s+5) := tr n50 (cst (st (6*s+8) (by unfold inT; omega)) (by omega) (c3 s hs).2.1 : R (6*s+1) (6*s+5))
  have n53 : R (4*s+5) (9*s+5) := tr n51 (hR.symm (cst (e1 (0) (by omega)).1 (by omega) (by omega) : R (9*s+5) (12*s+3)))
  have n54 : R (4*s+5) (8*s+8) := tr n52 (cst (st (6*s+4) (by unfold inT; omega)) (by omega) (c17 s hs).1 : R (6*s+5) (8*s+8))
  have n55 : R (4*s+5) (12*s+4) := tr n53 (hR.symm (cst (e0 (0) (by omega)).2.1 (by omega) (by omega) : R (12*s+4) (9*s+5)))
  have n56 : R (4*s+5) (5*s+5) := tr n54 (cst (st (4*s+1) (by unfold inT; omega)) (by omega) (c13 s hs).2.1 : R (8*s+8) (5*s+5))
  have n57 : R (4*s+5) (5*s+1) := tr n55 (hR.symm (cst (e2 (0) (by omega)).1 (by omega) (by omega) : R (5*s+1) (12*s+4)))
  have n58 : R (4*s+5) (7*s+6) := tr n56 (cst (st (7*s+4) (by unfold inT; omega)) (by omega) (c18 s hs).1 : R (5*s+5) (7*s+6))
  have n59 : R (4*s+5) (3*s+2) := tr n57 (hR.symm (cst (st (9*s+7) (by unfold inT; omega)) (by omega) (c14 s hs).2.2 : R (3*s+2) (5*s+1)))
  have n60 : R (4*s+5) (9*s+6) := tr n58 (cst (st (5*s+3) (by unfold inT; omega)) (by omega) (c15 s hs).1 : R (7*s+6) (9*s+6))
  have n61 : R (4*s+5) (7*s+7) := tr n59 (hR.symm (cst (st (5*s+2) (by unfold inT; omega)) (by omega) (c12 s hs).2.2 : R (7*s+7) (3*s+2)))
  have n62 : R (4*s+5) (4*s+1) := tr n60 (cst (st (3*s+3) (by unfold inT; omega)) (by omega) (c13 s hs).1 : R (9*s+6) (4*s+1))
  have n63 : R (4*s+5) (9*s+9) := tr n61 (hR.symm (cst (st (3*s) (by unfold inT; omega)) (by omega) (c9 s hs).2.1 : R (9*s+9) (7*s+7)))
  have n64 : R (4*s+5) (10*s+6) := tr n62 (cst (st (8*s+8) (by unfold inT; omega)) (by omega) (c17 s hs).2.1 : R (4*s+1) (10*s+6))
  have n65 : R (4*s+5) (3*s+1) := tr n63 (hR.symm (cst (st (9*s+8) (by unfold inT; omega)) (by omega) (c16 s hs).2.1 : R (3*s+1) (9*s+9)))
  have n66 : R (4*s+5) (6*s+6) := tr n64 (cst (st (2*s+3) (by unfold inT; omega)) (by omega) (c10 s hs).1 : R (10*s+6) (6*s+6))
  have n67 : R (4*s+5) (7*s+5) := tr n65 (hR.symm (cst (st (5*s+4) (by unfold inT; omega)) (by omega) (c11 s hs).2.2 : R (7*s+5) (3*s+1)))
  have n68 : R (4*s+5) (6*s+2) := tr n66 (cst (st (6*s+3) (by unfold inT; omega)) (by omega) (c2 s hs).2.1 : R (6*s+6) (6*s+2))
  have n69 : R (4*s+5) (3*s-1) := tr n67 (hR.symm (cst (st (9*s+10) (by unfold inT; omega)) (by omega) (c19 s hs).2.2 : R (3*s-1) (7*s+5)))
  have n70 : R (4*s+5) (4*s+2) := tr n68 (cst (st (6*s+7) (by unfold inT; omega)) (by omega) (c8 s hs).2.1 : R (6*s+2) (4*s+2))
  have n71 : R (4*s+5) (2*s+5) := tr n69 (cst (Gg00 (s-6) (by omega)) (by omega) (by omega) : R (3*s-1) (2*s+5))
  have n72 : R (4*s+5) (3*s+4) := tr n69 (hR.symm (cst (e0 (0) (by omega)).2.2 (by omega) (by omega) : R (3*s+4) (3*s-1)))
  have n73 : R (4*s+5) (8*s+5) := tr n70 (cst (st (8*s+7) (by unfold inT; omega)) (by omega) (c20 s hs).2.2 : R (4*s+2) (8*s+5))
  have n74 : R (4*s+5) (4*s-2) := tr n71 (hR.symm (cst (e0 (s-6) (by omega)).2.2 (by omega) (by omega) : R (4*s-2) (2*s+5)))
  have n75 : R (4*s+5) (5*s+4) := tr n73 (cst (st (4*s+4) (by unfold inT; omega)) (by omega) (c11 s hs).2.1 : R (8*s+5) (5*s+4))
  have n76 : R (4*s+5) (2*s+4) := tr n74 (hR.symm (cst (e1 (s-6) (by omega)).2.2 (by omega) (by omega) : R (2*s+4) (4*s-2)))
  have n77 : R (4*s+5) (8*s+3) := tr n75 (cst (st (7*s+5) (by unfold inT; omega)) (by omega) (c19 s hs).1 : R (5*s+4) (8*s+3))
  have n78 : R (4*s+5) (10*s+13) := tr n76 (hR.symm (cst (st (2*s-4) (by unfold inT; omega)) (by omega) (c5 s hs).1 : R (10*s+13) (2*s+4)))
  have n79 : R (4*s+5) (6*s+9) := tr n77 (cst (e3 (s-6) (by omega)).2.2 (by omega) (by omega) : R (8*s+3) (6*s+9))
  have n80 : R (4*s+5) (10*s+10) := tr n78 (hR.symm (cst (st (2*s-1) (by unfold inT; omega)) (by omega) (c7 s hs).1 : R (10*s+10) (10*s+13)))
  have n81 : R (4*s+5) (7*s+3) := tr n79 (hR.symm (cst (Gg30 (s-6) (by omega)) (by omega) (by omega) : R (7*s+3) (6*s+9)))
  have n82 : R (4*s+5) (7*s+8) := tr n80 (hR.symm (cst (st (5*s+1) (by unfold inT; omega)) (by omega) (c14 s hs).1 : R (7*s+8) (10*s+10)))
  refine ⟨n15, ?_⟩
  intro y h2 hy
  have A00 : ∀ j, j < s-5 → R (4*s+5) (3*s-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n69 (cst (Gg00 (j-0) (by omega)) (by omega) (by omega))
  have A01 : ∀ j, j < s-5 → R (4*s+5) (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n43 (cst (Gg01 (j-0) (by omega)) (by omega) (by omega))
  have A02 : ∀ j, j < s-5 → R (4*s+5) (9*s+5 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n53 (cst (Gg02 (j-0) (by omega)) (by omega) (by omega))
  have A10 : ∀ j, j < s-5 → R (4*s+5) (3*s+4 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n72 (cst (Gg10 (j-0) (by omega)) (by omega) (by omega))
  have A11 : ∀ j, j < s-5 → R (4*s+5) (12*s+3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n51 (cst (Gg11 (j-0) (by omega)) (by omega) (by omega))
  have A12 : ∀ j, j < s-5 → R (4*s+5) (9*s+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n37 (cst (Gg12 (j-0) (by omega)) (by omega) (by omega))
  have A20 : ∀ j, j < s-5 → R (4*s+5) (7*s+8 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n82 (cst (Gg20 (j-0) (by omega)) (by omega) (by omega))
  have A21 : ∀ j, j < s-5 → R (4*s+5) (12*s+4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n55 (cst (Gg21 (j-0) (by omega)) (by omega) (by omega))
  have A22 : ∀ j, j < s-5 → R (4*s+5) (5*s+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n41 (cst (Gg22 (j-0) (by omega)) (by omega) (by omega))
  have A30 : ∀ j, j < s-5 → R (4*s+5) (7*s+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n81 (cst (Gg30 (j-0) (by omega)) (by omega) (by omega))
  have A31 : ∀ j, j < s-5 → R (4*s+5) (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n39 (cst (Gg31 (j-0) (by omega)) (by omega) (by omega))
  have A32 : ∀ j, j < s-5 → R (4*s+5) (5*s - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ s-6) by omega) with e
    · exact tr n49 (cst (Gg32 (j-0) (by omega)) (by omega) (by omega))
  exact cov s hs (fun y => R (4*s+5) y)
    (fun j hj => ⟨A00 j hj, A01 j hj, A02 j hj⟩)
    (fun j hj => ⟨A10 j hj, A11 j hj, A12 j hj⟩)
    (fun j hj => ⟨A20 j hj, A21 j hj, A22 j hj⟩)
    (fun j hj => ⟨A30 j hj, A31 j hj, A32 j hj⟩)
    n9 n46 n8 n44 n7 n14 n24 n25 n68 n27 n26 n52 n5 n17 n12 n21 n76 n33 n11 n10 n15 n3 n78 n19 n38 n22 n70 n6 n48 n61 n31 n66 n23 n65 n30 n75 n59 n0 n4 n18 n62 n56 n57 n80 n1 n40 n60 n20 n50 n28 n63 n29 n54 n64 n16 n58 n42 n67 n77 n45 n73 n32 n36 n34 n2 n13 y h2 hy

theorem pins (s : ℕ) (hs : 6 ≤ s) : Pins (12*s+9) (4*s+5) (12*s+7) (phi s) (8*s+10) (12*s+5) (10*s+7) (10*s+8) (10*s+10) (10*s+6) (4*s+4) (4*s+5) (10*s+7) (4*s+4) where
  he := by unfold Ad; omega
  hf := by unfold Ad; omega
  Te := by unfold inT; omega
  Tf := by unfold inT; omega
  h1 := (show phi s (12*s+9-(8*s+10)) = 10*s+7 by rw [show 12*s+9-(8*s+10) = 4*s-1 by omega]; exact (c0 s hs).1)
  h2 := by rw [(c1 s hs).1]; unfold Ad; omega
  h3 := by unfold Ad; omega
  h4 := by rw [(show phi s (12*s+9-(12*s+5)) = 6*s+3 by rw [show 12*s+9-(12*s+5) = 4 by omega]; exact (c2 s hs).1)]; unfold Ad; omega
  h5 := by rw [(c3 s hs).1]; unfold Ad; omega
  h6 := by unfold Ad; omega
  hP := by omega
  hQ := by omega
  hd := by omega
  lt := by omega
  dis := by omega

theorem good (s : ℕ) (hs : 6 ≤ s) (h3 : s % 3 ≠ 1) : Good (12*s+9) (4*s+5) (12*s+7) (phi s) where
  b1 := by omega
  b2 := by omega
  ne := by omega
  ns := by omega
  c1 := cop_small (4*s+5) (12*s+9) 3 1 6 (by omega) (by omega) (by omega) (by omega)
  c2 := cop_small (12*s+7) (12*s+9) 1 1 2 (by omega) (by omega) (by omega) (by omega)
  facts := facts s hs

end P11b


/-! ### The two sizes below the family: `n = 22` and `n = 34` -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_35 : ∃ τ : Fin 35 → Equiv.Perm (Fin 35), TriRot (adj 35) τ :=
  C7.pathRows 35 [0xe0f151a18030d1d091e1104130c060b161c022205100a140720121b191f0817210000,0x70d0e141917040c1c081d1022120b060a151b0321050f09131a1f11181e1620000000,0x15000c0d131816220b1b071c0f21110a0609141a0420050e0812191e171d1f00000010,0x1e14010b0c121715210a1a001b0e20100906081319221f050d071118161c0000000f1d,0x1a1d13020a0b11161420091901220d1f0f0806071218211e1b0c0010150000000e1c17,0x90807000102030a2221201f1e1d1c1b1a191817161514131211100f0000000b0c0d0e,0xf0e0d0c0b0a09081500010203042221201f1e1d1c1b1a191817160000001011121314,0x10161b19020e1e001f1203140d1a0c171d010405110b151c2113000000200f0918220a,0x171c1a010f1f0b201302150e060d181e000305120c161d22140000001b2111100a1904,0x1d1b0010200c211401160f060e191f070205130d171e0415000000031c221812110b1a,0x1c0711210d2215041710060f1a20080105140e181f031600000002001d1b1e1913120c,0x812220e041607181106101b21090005150f19200217000000011c0d1e031d1f1a1413,0x13040f031708191206111c220a070516101a210118000000001d0e141f02091e201b15,0x3100218091a1306121d040b080517111b220019000000071e0f15162001140a1f211c,0x1101190a1b1406131e030c090518121c04071a000000081f1016171d210002150b2022,0x1a0b1c1506141f020d0a0519131d03081b00000009201117181e0422071201160c21,0x1b0c1d16061520010e0b051a141e02091c0000000a211218191f03220408071300170d,0xd1e17061621000f0c051b151f010a1d0000000b2213191a2002040e03091c08140718,0x1f1806172207100d051c1620000b1e0000000c04141a1b2101030f19020a0e1d091508,0x1906180408110e051d1721070c1f0000000d03151b1c220002101a09010b200f1e0a16,0x6190309120f051e1822080d200000000e02161c1d040701111b0a17000c1a21101f0b,0x4020a1310051f1907090e210000000f01171d1e030800121c0b180c1a0d061b221120,0x10b141105201a030a0f220000001000181e1f020907131d0c190d21080e1b061c0412,0xc151205211b020b10040000001107191f20010a08141e0d1a0e2213090f001c061d03,0x161305221c010c110300000012081a2021000b09151f0e1b0f0414020a100d071d061e,0x1405041d000d120200000013091b2122070c0a16200f1c100315011f0b11170e081e06,0x5031e070e1301000000140a1c0604080d0b1721101d1102160020150c1222180f091f,0x21f080f1400000000150b1d0403090e0c1822111e120117052106200d130a16191007,0x2009101507000000160c1e03020a0f0d1904121f130018082206210b0e140105171a11,0xa111608000000170d1f02010b100e1a031320140719090406220c120f15210005181b,0x121709000000180e2001000c110f1b02142115081a0a0306040d131c10160b22070519,0x180a000000190f2100070d12101c01152216091b0b0206030e141d1a1117130c040805,0xb0000001a102207080e13111d001604170a1c0c0106020f151e1b05121819140d0309,0x1b110408090f14121e071703180b1d0d00060110161f1c050a13190c1a150e02,0x1c1203090a1004131f081802190c1e0e0706001117201d050b01141a150d1b160f] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_47 : ∃ τ : Fin 47 → Equiv.Perm (Fin 47), TriRot (adj 47) τ :=
  C7.pathRows 47 [0x12030b221b050c2b230726150d082a021417240a0420111c2518292c0e2e1e09210f1d19271a162d2813061f100000,0x2611040b211a060c2a220825140e0929031316232e051f101b2417282b0d2d1d0a201c1819152c2712071e0f000000,0x182510050b2019070c29210924130d0a28041215222d061e0f1a2316272a002c1c2e1b17142b2611081d0e0000001f,0x1317240f060b1f18080c28200a2312002e27051114212c071d0e1922152629012b1b1a162a2510091c0d0000001e2d,0x291216230e070b1e17090c271f2e2211012d26061013202b081c0d1821142528022a1915240f0a1b000000001d2c1a,0x23281115220d080b1d160a0c261e2d2110022c25070f121f2a091b0017201324270318140e2e1a010000001c2b1929,0xd222710142100090b1c152e0c251d2c200f032b24080e111e290a1a01161f12232617132d19020000001b2a182804,0x2c0021260f1320010a0b1b142d0c241c2b1f0e042a23090d101d282e1902151e1122161218030000001a2917270525,0x172b0120250e121f022e0b1a132c0c231b2a1e0d0529220a000f1c272d1803141d1015110400000019281626062421,0x5162a021f240d111e032d0b19122b0c221a291d000628212e010e1b262c1704131c1410000000182715250723200f,0x1e061529032e2300101d042c0f18112a0c2119281c010727202d020d1a252b160512130000001726142408221f0e1b,0x21201f1e1d1c1b1a191817161514131211100f0e0d00010203040506070809222e2d000000232425262728292a2b2c,0x1d1c1b1a191817161514131211100f0e29000102030405060708090a2e2d2c2b2a0000001e1f202122232425262728,0x20b231c041e2c2406271610072b01151825090321121d26192a2d0f0a1f08000000001a13281b172e291405201122,0xb241d030c2d2505281711062c00161926080222131e271a2b2e10092007230000001f1b0114291c180a2a15042112,0x251e020c2e2604291812052d0b171a27070123141f281b2c0a110821062400000013201c2200152a1d19092b16030d,0x1f010c0a27032a1913042e0e181b280600241520291c2d0912072205250000001423211d260b0d162b1e1a082c1702,0xc0928022b1a14030a0f191c29050d2516212a1d2e081306230426000000152401221e20270b0e172c1f1b072d18,0xc0829012c1b150209101a1d2a040e2617222b1e0a07140524032700000016250019231f0d21280b0f182d201c062e,0x72a002d1c160108111b1e2b030f2718232c1f0906150425022800000017260d1a0a24200c0e22290b10192e211d05,0x2b0d2e1d170007121c1f2c02102819242d200805160326012900000018270e1b09042521060c0f232a0b111a0a221e,0xe0a1e180d06131d202d0111291a252e210704170227002a00000019280f1c08031f26222c050c10242b0b121b0923,0x91f190e05141e212e00122a1b260a2206031801280d2b0000001a29101d0702202427230f2d040c11252c0b131c08,0x201a0f04151f220a0d132b1c27092305021900290e2c0000001b2a111e0601212507282408102e030c12262d0b141d,0x1b1003162023090e142c1d28082404011a0d2a0f2d0000001c2b121f05002226061e29252107110a020c13272e0b15,0x1102172124080f152d1e29072503001b0e2b102e0000001d2c1320040d2327051f162a261c22061209010c14280a0b,0x11822250710162e1f2a0626020d1c0f2c110a0000001e2d1421030e24280420170b2b27121d23051308000c152909,0x1923260611170a202b0527010e1d102d12090000001f2e1522020f25290321180b082c2800131e240414070d0c162a,0x242705121809212c0428000f1e112e1308000000200a16230110262a0222190b072b2d291a0d141f250315060e0c17,0x2804131908222d03290d101f120a1407000000210917240011272b01231a0b062c182e2a251b0e1520260216050f0c,0x3141a07230c022a0e112013091506000000220818250d12282c00241b0b052d19290a2b2e261c0f16212701170410,0x151b06240a012b0f122114081605000000230719260e13292d0d251c0b042e1a0c11092c022a271d10172228001803,0x1c052509002c1013221507170400000024061a270f142a2e0e261d0b030a1b0c1202082d16012b281e111823290d19,0x426080d2d1114231606180300000025051b2810152b0a0f271e0b02091c0c13011a072e1d17002c291f1219242a0e,0x27070e2e1215241705190200000026041c2911162c0910281f0b01081d0c140a1b00060f031e180d2d2a20131a252b,0x60f0a13162518041a0100000027031d2a12172d081129200b00071e0c150d1c102c050928021f190e2e2b21141b26,0x100914172619031b0000000028021e2b13182e07122a210b0d061f0c160e1d112d270408052901201a0f0a2c22151c,0x81518271a021c0d00000029011f2c14190a06132b220b0e05200c170f1e122e281d030711042a00211b10092d2316,0x1619281b011d0e0000002a00202d151a0905142c230b0f04210c18101f130a291e1702060712032b0d221c11082e24,0x1a291c001e0f0000002b0d212e161b0804152d240b1003220c19112014092a1f18250105170613022c0e231d12070a,0x2a1d0d1f100000002c0e220a171c0703162e250b1102230c1a122115082b2019260900041b180514012d0f241e1306,0xa0e20110000002d0f2309181d0602170d260b1201240c1b132216072c211a2708051e032b1c190415002e10251f14,0xf21120000002e102408191e05011809270b1300250c1c142317062d221b280704150e021f2c1d1a03160d0a112620,0x22130000000a1125071a1f04001908280b140d260c1d152418052e231c29060316210f0110202d1e1b02170e091227,0x14000000091226061b20030d1a07290b150e270c1e162519040a241d2a050217222810002311212e1f1c01180f0813,0x81327051c21020e1b062a0b160f280c1f17261a0309251e2b040118232914110d152412220a201d00191007,0x71428041d22010f1c052b0b17100a0c2018271b0208261f2c030019242a1506120e291625132309211e0d1a11] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_59 : ∃ τ : Fin 59 → Equiv.Perm (Fin 59), TriRot (adj 59) τ :=
  C7.pathRows 59 [0x2b0b34311f0c27082115352c043a182f3916051c1e380f0d2a3322300a07281410241b2d32060e362017022312291a131d0337092611252e190000,0x32a0c33301e0d26092014342b0539172e3815061b1d37100e2932212f0b0827133a231a2c31070f1f1622122819351c04360a2511242d18000000,0x2104290d322f1d0e250a1f13332a0638162d3714071a1c363a0f2831202e0c0926003922192b30081e15122718341b05350b2411232c1700000010,0x122005280e312e1c0f240b1e0032290737152c361308191b35391027301f2d0d0a25013821182a2f1d142617331a06340c2311222b160000003a09,0x25121f06270f302d1b10230c1d0131280836142b350009181a34383a262f1e2c0e0b2402372017291c1316321907330d2211212a15000000390a2e,0x1524121e0726102f2c1a3a220d1c0230270935132a34010a1719333739252e1d2b0f0c2303361f161b00311808320e2111202914000000380b2d28,0x301423121d08253a2e2b1939210e1b032f260a34002933020b1618323638242d1c2a100d2204351e1a011709310f20111f2813000000370c2c2715,0x162f1322121c0924392d2a1838200f1a042e250b33012832030c1517313537232c1b293a0e21053419020a30101f111e2700000000360d2b26141d,0xb152e0021121b0a23382c2917371f1019052d240c32022731040d1416303436222b1a28390f200618032f3a1e111d2601000000350e2a25131c33,0x2e0c142d0120121a0b22372b2816361e3a18062c230d31032630050e13152f3335212a192738101f1704391d111c2502000000340f2924001b3207,0x382d0d132c021f12190c21362a2715351d3917072b220e3004252f060f00142e323420291826373a16051c111b240300000033102823011a31081e,0x1b372c0e112b031e12180d2035292614341c3816082a210f2f05242e071001132d31331f281725001506361a2304000000323a2722021930091d39,0x111a362b0f012a041d12170e1f34282513331b3715092920102e06232d083a02002c30321e27162414071922050000003139262103182f0a1c3835,0x181119352a100229051c12160f1e33272400321a36140a281f132d07222c093903012b2f311d261521083a060000003038252004172e0b1b373423,0x2017111834293a0328061b1215101d32262301311935130b271e392c08212b0a3804022a2e301c250009070000002f37241f05162d0c1a36332214,0x81f1611173328390427071a12143a1c31252202301834000c261d382b09202a0b370503292d2f1b010a0000002e36231e06152c0d193532211324,0xd091e150b16322738052608191213391b302421032f1733013a251c372a0a1f290c360604282c2e020000002d35221d07142b0e1834312000231a,0x3534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918171615141300010203040000003738393a360f0e0d0c0b0a0908070605,0x2c2b2a292827262524232221201f1e1d1c1b1a1918171615140d000102030405060708090a0b0c0000002d2e2f303132333435363738393a100f0e,0xa3532200028072216362d031019303a17041d1f390e0c2b342331090629150f251c2e33050d000000182c0124212a1b371e0238082711262f1a0b,0x3633210a29062317372e020f1a311018031e203a0d0b2c35243208052a160e261d2f34040c0000002219092d0025122b1c381f013907281127301b,0x3422092a052418382f010e1b320f19021f21100c0a2d36253307042b170d271e3035030b0000001c231a37082e1326122c1d3920003a0629112831,0x23082b0425193930000d1c330e1a0120220f0b092e37263406032c180c281f3136020a0000001d32241b3538072f1427122d1e3a211310052a1129,0x72c03261a3a31130c1d340d1b0021230e0a082f38273505022d190b2920323701090000001e332a251c24363906301528122e1f1022140f042b11,0x2d02271b1032140b1e350c1c1322240d09073039283604012e1a0a2a21333800080000001f342b11261d0625373a05311629122f200f23150e032c,0x1281c0f33150a1f360b1d1423250c0806313a293703002f1b092b223439130700000020352c112d271e2e052638100432172a1230210e24160d02,0x291d0e34160920370a1e1524260b070532102a380213301c082c23353a140600000021362d112e01281f002f0427390f0333182b1231220d25170c,0x1e0d3517082138091f1625270a0604330f2b390114311d072d243610150500000022372e112f000b29202a133003283a0e0234192c1232230c2618,0xc36180722390820172628090503340e2c3a0015321e062e25370f160400000023382f1130130a192a211f2b14310229100d01351a2d1233240b27,0x371906233a0721182729080402350d2d101316331f052f26380e1703000000243930113114091a282b220b202c1532012a0f0c00361b2e1234250a,0x1a052410062219282a070301360c2e0f14173420043027390d1802000000253a31113215081b29092c23380a212d1633002b0e0b13371c2f123526,0x4250f05231a292b060200370b2f0e151835210331283a0c1901000000261032113316071c2a08272d241b3909222e1734132c0d0a14381d301236,0x260e04241b2a2c050113380a300d16193622023229100b1a00000000270f33113417061d2b0728372e25031c3a08232f1835142d0c0915391e3112,0x1003251c2b2d0400143909310c171a372301332a0f0a1b13000000280e34113518051e2c0629380d2f2627021d120724301936152e0b08163a1f32,0x2261d2c2e0313153a08320b181b382400342b0e091c14000000290d35113619041f2d052a39123330270c28011e0f0625311a37162f0a07171020,0x271e2d2f0214161007330a191c392513352c0d081d150000002a0c3611371a03202e042b3a1234213128010b29001f0e0526321b3817300906180f,0x1f2e300115170f0634091a1d3a2614362d0c071e160000002b0b3711381b02212f032c101235220e322928000a2a13200d0427331c391831080519,0x2f310016180e0535081b1e102715372e0b061f170000002c0a3811391c012230022d0f1236230d1a332a202913092b14210c0328341d3a19320704,0x321317190d0436071c1f0f2816382f0a0520180000002d0939113a1d002331012e0e1237240c1b03342b30212a14082c15220b0229351e101a3306,0x14181a0c0337061d200e29173930090421190000002e083a11101e132432002f0d1238250b1c0205352c3331222b15072d16230a012a361f0f1b34,0x191b0b0238051e210d2a183a310803221a0000002f0710110f1f14253313300c1239260a1d010435362d153432232c16062e172409002b37200e1c,0x1c0a0139041f220c2b1910320702231b00000030060f110e2015263414310b123a27091e0003361d372e1a163533242d17052f182508132c38210d,0x9003a0320230b2c1a0f330601241c00000031050e110d2116273515320a121028081f1302371e0c382f1d1b173634252e180430192607142d3922,0x13100221240a2d1b0e340500251d00000032040d110c22172836163309120f2907201401381f0b233930081e1c183735262f1903311a2706152e3a,0xf012225092e1c0d350413261e00000033030c110b23182937173408120e2a0621150039200a24103a3114071f1d19383627301a02321b2805162f,0x2326082f1d0c360314271f00000034020b110a24192a38183507120d2b052216133a2109250f3010320e1506201e1a393728311b01331c290417,0x242707301e0b370215282000000035010a1109251a2b39193606120c2c04231714102208260e31180f33130d1605211f1b3a3829321c00341d2a03,0x2806311f0a38011629210000003600091108261b2c3a1a3705120b2d032418150f2307270d3219020e3425140c170422201c10392a331d13351e2b,0x53220093900172a220000003713081107271c2d101b3804120a2e022519160e2406280c331a012c0d352926150b180323211d0f3a2b341e14361f,0x3321083a13182b230000003814071106281d2e0f1c390312092f01261a170d2505290b341b002d200c36042a27160a190224221e0e102c351f1537,0x22071014192c240000003915061105291e2f0e1d3a0212083000271b180c26042a0a351c132e21380b3734032b2817091a0125231f0d0f2d362016,0x60f151a2d250000003a160511042a1f300d1e100112073113281c190b27032b09361d142f2239170a382335022c2918081b002624200c0e2e3721,0xe161b2e2600000010170411032b20310c1f0f0012063214291d1a0a28022c08371e1530233a18220939052436012d2a19071c132725210b0d2f38,0x171c2f270000000f180311022c21320b200e13120533152a1e1b0929012d07381f16312410192339083a0d042537002e2b1a061d142826220a0c30,0x1d30280000000e190211012d22330a210d14120434162b1f1c082a002e0639201732250f1a243a31070b180c032638102f2c1b051e152927230913,0x31290000000d1a0111002e233409220c15120335172c201d072b132f053a211833260e1b2510320a060f1e190b02273914302d1c041f162a282408,0x2a0000000c1b0011132f243508230b16120236182d211e062c14300410221934270d1c260f330907050e321f1a0a01283a15312e1d0320172b2925,0xb1c13111430253607240a17120137192e221f052d1531030f231a35280c1d270e34080626040d2b33201b0900291016322f1e0221182c2a,0xa1d141115312637062509181200381a2f2320042e1632020e241b36290b1e280d350705272b030c212c34101c08132a0f1733301f0122192d] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_71 : ∃ τ : Fin 71 → Equiv.Perm (Fin 71), TriRot (adj 71) τ :=
  C7.pathRows 71 [0x3d26173e0c08390e2b063f2538241a3c11292e430a230f1c1831402045273504460b443b1e151207023a142809333037101d222c03323605412a342f211942131f162d1b0d0000,0x213c27183d0d09380f46073e2637251b3b122a19420b24101d303f44283405450c433a1f161308033915290a322f36111e232c04313506402b332e221a411420172d1c0e000000,0x43223b28193c0e0a371045083d2736261c3a132b1a410c25112f3e293306440d4239201714090438162a0b312e35121f242c053034073f463200231b401521182d1d0f0000001e,0x2a42233a291a3b0f0b361144093c2835271d39142e1b400d26323d4607430e41382118150a0537172b0c3000341320252c062f33083e453101241c3f1622192d1e100000001f12,0x312b4124392a1b3a100c3512430a3b2934281e3815451c3f0e003c08420f40372219160b063618460d2f01331421262c072e32093d443002251d3e17231a2d1f11000000201327,0x930464025382b1c39110d3413420b3a2a33291f3716441d3e013b41103f36231a170c073519450e2e02321522272c0800310a3c432f03261e3d18241b2d20120000002114280f,0x400a2f453f2637461d38120e3314410c392b322a203617431e023a113e35241b180d08341a440f0003311623282c0901300b3b422e04271f3c19251c2d2113000000221529103d,0x123f0b2e443e2736451e37130f3215400d3846312b2135184203393d34251c190e09331b43100104301724292c0a022f0c3a41000528203b1a261d2d221400000023162a113c1f,0x3c133e0c00433d2835441f36141031163f0e37453046223419043833261d1a0f0a321c421102052f18252a2c0b032e0d3940010629213a1b271e2d231500000024172b123b2041,0x323b143d0d01423c2934432035151130173e0f36442f4523330537271e1b100b311d411203062e19262b2c0c04000e383f02072a22391c281f2d2416000000251846133a21401a,0x28313a153c0e02413b2a3342213416122f183d1035432e442406361f1c110c301e40130407001a27462c0d05010f373e03082b23381d29202d25170000002619451439223f1b32,0x20293039163b0f03403a2b3241223317132e193c113442004307351d120d2f1f3f140508011b28452c0e060210363d04094624371e2a212d2618000000271a441538233e1c3125,0x1e212a2f38173a10043f3946314023321814001a3b123341010834130e2e203e150609021c29442c0f070311353c050a4525361f2b222d2719000000281b431637243d1d302642,0x141f222b2e37183911053e3845303f24311915011b3a13324009330f00213d16070a031d2a432c10080412343b060b4426352046232d281a000000291c421736253c1e2f274102,0x10152023460036193812063d37442f3e25301a16021c3914310a3201223c17080b041e2b422c11090513333a070c4327342145242d291b0000002a1d411835263b1f2e2840033f,0x2111621244501351a3713073c36432e3d262f1b17031d38150b31233b18090c051f46412c120a06143239080d4228332244252d2a1c0000002b1e401934273a2000293f043e30,0x2403121722254402341b3614083b3542003c272e1c18041e370c303a190a0d062045402c130b07153138090e4129322343262d2b1d000000461f3f1a33283921012a3e053d2f16,0x392504131823264303331c3515093a3441013b28001d19051f0d2f1a0b0e0721443f2c140c081630370a0f402a312442272d461e00000045203e1b32293822022b3d063c2e1736,0x1b382605141924274204321d34160a393340023a29011e1a060e2e0c0f0822433e2c150d09172f360b103f2b302541282d451f00000044213d1c312a372303463c073b00183520,0xd1c372706151a25284105311e33170b38323f03392a021f1b0f00100923423d2c160e0a182e350c113e462f2640292d442000000043223c1d302b362404453b083a0119342107,0x110e1d362807161b26294006301f32180c37313e04382b032010010a24413c2c170f0b1900340d123d452e273f2a2d432100000042233b1e2f46352505443a0939021a3322081c,0xb120f1e352908171c272a3f072f2031190d36303d05374604110225403b2c18100c1a01330e133c4400283e2b2d422200000041243a1f2e4534260643390a38031b3223091d21,0x260c13101f342a09181d282b3e082e21301a0e352f3c06364512033f3a2c19110d1b02320f143b4301293d462d412300000040253920004433270742380b37041c31240a1e2205,0x3e270d141120332b0a191e29463d0900222f1b0f342e3b07351304392c1a120e1c033110153a42022a3c452d40240000003f263821014332280841370c36051d30250b1f230644,0x383d280e15122132460b1a1f2a453c0a01232c1c1033003a081405341b130f1d043011163941032b3b442d3f250000003e273722024231290940360d35061e2f260c202407432e,0x2c373c290f16132231450c1b202b443b0b0224001d1132013915061c14101e052f1217384004463a432d3e260000003d2836230341302a0a3f350e34071f2e270d212508423309,0x1d2c363b2a1017142330440d1c2146433a0c0325011e123102160715111f062e1318373f054539422d3d270000003c29352404402f2b0b3e340f33082000280e22260941320a38,0x161e2c353a2b111815242f430e1d224542390d0426021f13301708122007001419363e064438412d3c280000003b2a3425053f2e460c3d331032092101290f23270a40310b3703,0x13171f2c343946121916252e420f1e234441380e05270320141809210801151a353d074337402d3b290000003a2b3326063e00450d3c3211310a22022a1024280b3f300c36042f,0x221418202c333845131a17260041101f244340370f06280421190a0902161b343c0842363f2d3a2a00000039463227073d01440e3b3112300b23032b1125290c3e2f0d35052e15,0xa231519212c323744141b18270140112025423f36100729051a0b03171c333b0941353e2d392b00000038453128083c02430f3a30132f0c24044612262a0d3d2e0e3406001622,0x40b24161a222c313643151c1928023f122126413e3511082a1b0c181d323a0a40343d2d384600000037443029093b034210392f142e0d25054513272b0e3c000f330701172306,0x19050c25171b232c303542161d1a29033e132227403d3412091c0d1e31390b3f333c2d374500000036432f2a0a3a044111382e15000e2606441428460f3b01103208021824072b,0x1f1a060d26181c242c2f3441171e1b2a043d1423283f3c33131d0e30380c3e323b2d364400000035422e2b0b39054012370016010f270743152945103a0211310903192508460a,0x2f201b070e27191d252c2e3340181f1c2b053c1524293e3b321e0f370d3d313a2d3543000000344100460c38063f133601170210280842162a4411390312300a041a2609450b14,0x362e211c080f281a1e262c00323f19201d46063b16252a3d3a1f100e3c30392d3442000000334001450d37073e143502180311290941172b43123804132f0b051b270a440c1531,0xf3500221d0910291b1f272c01313e1a211e45073a17262b3c20113b2f382d3341000000323f02440e36083d1534031904122a0a40184642133705142e0c061c280b430d163039,0x3a103401231e0a112a1c20282c02303d1b221f44083918274621122e372d3240000000313e03430f35093c1633041a05132b0b3f19454114360615000d071d290c420e172f383b,0x39113302241f0b122b1d21292c032f3c1c232043093819282213362d313f000000303d044210340a3b1732051b0614460c3e1a444015350716010e081e2a0d410f182e373a45,0x35013812320325200c13461e222a2c042e3b1d2421420a371a23142d303e0000002f3c054111330b3a1831061c0715450d3d1b433f16340817020f091f2b0e4010190036394429,0x2d34023713310426210d14451f232b2c05003a1e2522410b3624152f3d0000002e3b064012320c391930071d0816440e3c1c423e1733091803100a20460f3f111a013538432a1b,0x2e2d33033614300527220e15442024462c0601391f2623400c25163c000000003a073f13310d381a2f081e0917430f3b1d413d18320a1904110b2145103e121b023437422b1c35,0x3b002d320435152f0628230f16432125452c0702382027243f26170000000139083e14300e371b2e091f0a1842103a1e403c19310b1a05120c2244113d131c03333641461d340d,0x33a012d310534162e07292410174222264418084637212825270000000238093d152f0f361c000a200b194111391f3f3b1a300c1b06130d2343123c141d04323540451e330e3e,0x333231302f2e000102030405060708090a0b0c0d0e0f10111200000035363738393a3b3c3d3e3f40414243444546342a292827262524232221201f1e1d1c1b1a19181716151413,0x4241403f3e3d3c3b3a393837363534333231302f03000102000000434445462b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504,0x25163f0b073a0d2a0540243923193d1028174409220e1b000000413e1f462636032b0a453c1d141106013b1327080031380f1c212c0233370442293530201843121e15321a0c34,0x15400a063b0c290441233a22183e0f27164508210d1a0000003342243f1e2b2537022a09463d1c131005003c1226073532390e1b202c01343803432836311f1744111d142d190b,0x4109053c0b280342223b21173f0e26154607200c190000000a34431423401d2a24380129082b3e1b120f042e3d11250636333a0d1a1f2c00353902442737321e1645101c132d18,0x8043d0a270243213c2016400d25142b061f0b1800000009173544421322411c2923390028072a3f1a110e032f3e10240537343b0c191e2c2e363a01452638331d15460f1b122d,0x2b3e09260144203d1f15410c24132a051e0a17000000081603364507431221421b28223a2e2706294019100d02303f0f230438353c0b181d2c2f373b00462539341c142d0e1a11,0x3f082500451f3e1e14420b231229041d091600000007152d1037460206441120431a27213b2f26052841180f0c0131400e220339363d0a171c2c30383c2e2b243a351b132a0d19,0x7242e461e3f1d13430a221128031c081500000006142d0f00381840010545101f441926203c3025042742170e0b2b32410d21023a373e09161b2c31393d2f2a233b361a12290c,0x232f2b1d401c124409211027021b071400000005132d0e170b392a06410004460f1e4518251f3d3124032643160d0a2e33420c20013b383f08151a2c323a3e3029223c37191128,0x302a1c411b114508200f26011a061300000004122d0d160a273a292205422e032b0e1d4617241e3e3223022544150c092f34430b1f003c39400714192c333b3f3128213d381810,0x291b421a1046071f0e250019051200000003112d0c1509260f3b28312104432f022a0d1c2b16231d3f3322012445140b083035440a1e2e3d3a410613182c343c403227203e3917,0x1a43190f2b061e0d242e18041100000002102d0b1408250e163c2728322003443001290c1b2a15221c403421002346130a07313645091d2f3e3b420512172c353d4133261f3f3a,0x44180e2a051d0c232f170310000000010f2d0a1307240d153b3d261927331f02453100280b1a2914211b4135202e222b120906323746081c303f3c430411162c363e4234251e40,0x170d29041c0b223016020f000000000e2d091206230c143c413e25451826341e0146322e270a192813201a42361f2f212a11080533382b071b31403d440310152c373f4335241d,0xc28031b0a213115010e0000002e0d2d081105220b133d421c3f2416461725351d002b332f26091827121f1943371e30202910070434392a061a32413e45020f142c3840443623,0x27021a09203214000d0000002f0c2d071004210a123e431b2240230b152b1624361c2e2a343025081726111e1844381d311f280f0603353a29051933423f46010e132c39414537,0x119081f33132e0c000000300b2d060f032009113f441a21384122260a142a1523371b2f29353124071625101d1745391c321e270e0502363b2804183443402b000d122c3a4246,0x18071e34122f0b000000310a2d050e021f081040451920392b422100250913291422381a30283632230615240f1c16463a1b331d260d0401373c2703173544412a2e0c112c3b43,0x61d3511300a00000032092d040d011e070f4146181f3a2a444320172e240812281321391931273733220514230e1b152b3b1a341c250c0300383d260216364542292f0b102c3c,0x1c3610310900000033082d030c001d060e422b171e3b29453d441f05162f2307112712203a1832263834210413220d1a142a3c19351b240b022e393e25011537464328300a0f2c,0x370f320800000034072d020b2e1c050d432a161d3c28463e2c451e1b04153022061026111f3b1733253935200312210c1913293d18361a230a012f3a3f240014382b442731090e,0xe330700000035062d010a2f1b040c4429151c3d272b3f2c0d461d381a03143121050f25101e3c1634243a361f0211200b1812283e173719220900303b40232e13392a45263208,0x340600000036052d0009301a030b4528141b3e262a402c0c072b1c0d391902133220040e240f1d3d1535233b371e01101f0a1711273f16381821082e313c41222f123a29462533,0x500000037042d2e083119020a4627131a3f2529412c0b06342a1b350c3a180112331f030d230e1c3e1436223c381d000f1e091610264015391720072f323d422130113b282b24,0x38032d2f07321801092b261219402428422c0a053523291a04360b3b170011341e020c220d1b3f1337213d391c2e0e1d08150f2541143a161f0630333e432031103c272a,0x39022d3006331700082a251118412327432c090436222928193203370a3c162e10351d010b210c1a401238203e3a1b2f0d1c07140e2442133b151e0531343f441f2b0f3d26] (by decide +kernel)


theorem tri_eleven (s : ℕ) (hs : 2 ≤ s) :
    ∃ τ : Fin (12*s+9+2) → Perm (Fin (12*s+9+2)), TriRot (adj (12*s+9+2)) τ := by
  by_cases h6 : 6 ≤ s
  · by_cases h3 : s % 3 = 2
    · exact tri_of_pattern (12*s+9) (4*s+5) (12*s+7) (P11b.phi s) (P11b.good s h6 (by omega)) (8*s+10) (12*s+5) (10*s+7) (10*s+8) (10*s+10) (10*s+6) (4*s+4) (4*s+5) (10*s+7) (4*s+4) (P11b.pins s h6) (P11b.conn s h6)
    · exact tri_of_pattern (12*s+9) (4*s+1) (2) (P11a.phi s) (P11a.good s h6 h3) (8*s+2) (4) (2*s) (2*s-1) (2*s-2) (2*s+2) (4*s) (4*s+1) (2*s-1) (4*s) (P11a.pins s h6) (P11a.conn s h6)
  · interval_cases s
    · exact tri_35
    · exact tri_47
    · exact tri_59
    · exact tri_71

end OMA.PathCompl.C2

namespace OMA.PathCompl.C10
open Equiv OMA.PathCompl

/-- `σ` is a rotation system of the graph `G` all of whose faces are triangles. -/
private structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
  cyc : ∀ v, (σ v).IsCycle
  supp : ∀ v u, σ v u ≠ u ↔ G v u
  tri : ∀ u v, G u v → σ (σ v u) v = u

/-- Replace the edge `xy` by `uw`, where `u = σ y x`, `w = σ x y` are the third vertices of its faces. -/
private def flipG {V : Type} (G : V → V → Prop) (x y u w : V) : V → V → Prop := fun a b =>
  (G a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)) ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)

private def flipR {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w : V) : V → Perm V := fun v =>
  if v = x then swap y w * σ x
  else if v = y then swap x u * σ y
  else if v = u then swap w x * σ u
  else if v = w then swap u y * σ w
  else σ v

/-- The labels: `phiN s` permutes the labels in zero-sum triples modulo `12s+8`; other numbers are fixed. -/
private def phiN (s x : ℕ) : ℕ :=
  if x = 6 then 9*s+4 else if x = 9*s+4 then 3*s-2 else if x = 3*s-2 then 6
  else if x = 12*s+2 then 9*s+9 else if x = 9*s+9 then 3*s+5 else if x = 3*s+5 then 12*s+2
  else if x = 3 then 6*s else if x = 6*s then 6*s+5 else if x = 6*s+5 then 3
  else if x = 3*s-1 then 3*s+1 else if x = 3*s+1 then 6*s+8 else if x = 6*s+8 then 3*s-1
  else if x = 3*s+2 then 3*s+4 else if x = 3*s+4 then 6*s+2 else if x = 6*s+2 then 3*s+2
  else if x = 6*s+3 then 9*s+6 else if x = 9*s+6 then 9*s+7 else if x = 9*s+7 then 6*s+3
  else if x = 6*s+4 then 6*s+6 else if x = 6*s+6 then 12*s+6 else if x = 12*s+6 then 6*s+4
  else if x % 3 = 0 ∧ 6*s+9 ≤ x ∧ x ≤ 9*s+3 then x-6*s-7
  else if x % 3 = 2 ∧ 2 ≤ x ∧ x ≤ 3*s-4 then 6*s+1-2*x
  else if x % 6 = 3 ∧ 9 ≤ x ∧ x ≤ 6*s-3 then (18*s+15-x)/2
  else if x % 3 = 1 ∧ 9*s+10 ≤ x ∧ x ≤ 12*s+4 then 30*s+19-2*x
  else if x % 6 = 5 ∧ 6*s+11 ≤ x ∧ x ≤ 12*s-1 then (18*s+13-x)/2
  else if x % 3 = 1 ∧ 3*s+7 ≤ x ∧ x ≤ 6*s+1 then x+6*s+3
  else if x % 3 = 0 ∧ 9*s+12 ≤ x ∧ x ≤ 12*s+3 then 30*s+20-2*x
  else if x % 6 = 2 ∧ 6*s+14 ≤ x ∧ x ≤ 12*s-4 then (18*s+12-x)/2
  else if x % 3 = 2 ∧ 3*s+8 ≤ x ∧ x ≤ 6*s-1 then x+6*s+4
  else if x % 3 = 1 ∧ 6*s+10 ≤ x ∧ x ≤ 9*s+1 then 18*s+14-2*x
  else if x % 6 = 0 ∧ 12 ≤ x ∧ x ≤ 6*s-6 then (6*s+2-x)/2
  else if x % 3 = 1 ∧ 4 ≤ x ∧ x ≤ 3*s-5 then x+6*s+6
  else x

/-- Membership in the label set `T = Z_m \ {0, 1, -1, -(6s+1), -3}`. -/
private def inT (s x : ℕ) : Prop := 2 ≤ x ∧ x ≤ 12*s+6 ∧ x ≠ 6*s+7 ∧ x ≠ 12*s+5

/-- Vertices: `Z_m` and two apexes `A = inr false`, `B = inr true`. -/
private abbrev V (s : ℕ) := ZMod (12*s+8) ⊕ Bool

/-- Local rotation, as a function: `ρ(6s+1)=A`, `ρ(A)=6s+7`, `ρ(3)=B`, `ρ(B)=12s+5`, `ρ(x)=φ(-x)`. -/
private def rhoF (s : ℕ) : V s → V s
  | .inr false => .inl ((6*s+7 : ℕ) : ZMod (12*s+8))
  | .inr true => .inl ((12*s+5 : ℕ) : ZMod (12*s+8))
  | .inl x => if x.val = 6*s+1 then .inr false else if x.val = 3 then .inr true
      else if x.val = 0 ∨ x.val = 1 ∨ x.val = 12*s+7 then .inl x
      else .inl ((phiN s (12*s+8 - x.val) : ℕ) : ZMod (12*s+8))

/-- `K_{m+2}` minus the cycle with steps `±1` and minus the edge `AB`. -/
private def G0 (s : ℕ) : V s → V s → Prop
  | .inl a, .inl b => b - a ≠ 0 ∧ b - a ≠ 1 ∧ b - a ≠ -1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

private def tr (s : ℕ) (a : ZMod (12*s+8)) : Perm (V s) := (Equiv.addLeft a).sumCongr (Equiv.refl Bool)

/-- The base rotation system: translates of `ρ` at `Z_m`, the shifts by `6s+1` and `3` at the apexes. -/
private def sig0 (s : ℕ) (rho : Perm (V s)) : V s → Perm (V s)
  | .inl a => tr s a * rho * (tr s a)⁻¹
  | .inr false => tr s ((6*s+1 : ℕ) : ZMod (12*s+8))
  | .inr true => tr s ((3 : ℕ) : ZMod (12*s+8))


/-- The label `k` in `Z_m`, as a vertex. -/
private def pt (s k : ℕ) : V s := .inl ((k : ℕ) : ZMod (12*s+8))

private def G1 (s : ℕ) := flipG (G0 s) (pt s 0) (pt s (12*s+2)) (pt s (9*s+3)) (pt s (9*s+4))
private def G2 (s : ℕ) := flipG (G1 s) (.inr false) (pt s (6*s+1)) (pt s 0) (pt s (12*s+2))
private def G3 (s : ℕ) := flipG (G2 s) (pt s (9*s+6)) (pt s (9*s)) (pt s (6*s+1)) (pt s (6*s+2))
private def G4 (s : ℕ) := flipG (G3 s) (.inr true) (pt s (9*s+3)) (pt s (9*s)) (pt s (9*s+6))

/-! ### Part 1 -/


theorem l1_symm {n : ℕ} {a b : Fin n} (h : adj n a b) : adj n b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem l1_card (n : ℕ) (hn : 1 ≤ n) : Nat.card (Dart n) + 3 * n = n * n + 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let B : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let C : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hA : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]; simp
  have hB : B.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hC : C.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hmA : ∀ p, p ∈ A ↔ p.1.val = p.2.val := by
    rintro ⟨a, b⟩
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; rfl
    · intro h; exact ⟨a, rfl, Fin.ext h⟩
  have hmB : ∀ p, p ∈ B ↔ p.1.val + 1 = p.2.val := by
    rintro ⟨a, b⟩
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have hb := b.isLt
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext h⟩
  have hmC : ∀ p, p ∈ C ↔ p.2.val + 1 = p.1.val := by
    rintro ⟨a, b⟩
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have ha := a.isLt
      exact ⟨⟨b.val, by omega⟩, Fin.ext h, Fin.ext rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hmA] at h1; rw [hmB] at h2; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_union, hmA, hmB] at h1; rw [hmC] at h2; omega
  have hnot : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) = A ∪ B ∪ C := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, hmA, hmB, hmC]
    simp only [Finset.mem_univ, true_and, adj, ne_eq, Fin.ext_iff]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hnot, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hD : Nat.card (Dart (m+1)) = (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD]
  omega

theorem l1_faces (n : ℕ) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) :
    3 * faces n σ ≤ Nat.card (Dart n) ∧
      ((∀ u v, adj n u v → σ (σ v u) v = u) → 3 * faces n σ = Nat.card (Dart n)) := by
  classical
  have hmem : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    rw [← Equiv.Perm.mem_support, (h v).2]; simp
  have hstep : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    have h1 : σ p.1.2 p.1.1 ≠ p.1.1 := (hmem _ _).2 (l1_symm p.2)
    exact (hmem _ _).1 (fun e => h1 ((σ p.1.2).injective e))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), hstep p⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, f p = f0 p := fun p => rfl
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  have hF : faces n σ = Nat.card (Quot r) := rfl
  have hpow : ∀ (k : ℕ) (x : Dart n), Quot.mk r ((f ^ k) x) = Quot.mk r x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact (Quot.sound (r := r) (a := x) (b := f x) rfl).symm
  have hsame : ∀ x y : Dart n, Quot.mk r x = Quot.mk r y → f.SameCycle x y := by
    intro x y e
    let L : Quot r → Quotient (Equiv.Perm.SameCycle.setoid f) :=
      Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid f)) (by
        intro a b hab
        apply Quotient.sound
        have : b = f a := Subtype.ext hab
        show f.SameCycle a b
        rw [this]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    exact Quotient.exact (congrArg L e)
  have h1 : ∀ x : Dart n, f x ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : x.1.2 = x.1.1 := e'.1
    exact x.2.1 h2.symm
  have h2 : ∀ x : Dart n, f (f x) ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h3 : σ x.1.2 x.1.1 = x.1.1 := e'.1
    exact (hmem _ _).2 (l1_symm x.2) h3
  let g : Quot r × Fin 3 → Dart n := fun c => (f ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (f ^ i.val) c.out = (f ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quot.mk r) e
      rwa [hpow, hpow, Quot.out_eq, Quot.out_eq] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (f.injective e)
             | exact h1 x (f.injective e).symm)
    rw [hij]
  have hcard : Nat.card (Quot r × Fin 3) = 3 * faces n σ := by
    rw [Nat.card_prod, Nat.card_fin, hF, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hcard]
    exact Nat.card_le_card_of_injective g ginj
  · intro tri
    have h3 : f ^ 3 = 1 := by
      ext1 x
      have t1 := tri _ _ x.2
      have t2 := tri _ _ (hstep x)
      rw [t1] at t2
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      apply Subtype.ext
      show (σ (σ x.1.2 x.1.1) x.1.2, σ (σ (σ x.1.2 x.1.1) x.1.2) (σ x.1.2 x.1.1)) = x.1
      rw [t1]
      exact Prod.ext rfl t2
    have gsurj : Function.Surjective g := by
      intro p
      obtain ⟨k, hk⟩ := (hsame (Quot.mk r p).out p (Quot.out_eq _)).exists_nat_pow_eq
      refine ⟨(Quot.mk r p, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
      show (f ^ (k % 3)) (Quot.mk r p).out = p
      rw [← pow_eq_pow_mod k h3]
      exact hk
    rw [← hcard]
    exact Nat.card_eq_of_bijective g ⟨ginj, gsurj⟩

theorem genus_of_triRot (n g : ℕ) (σ : Fin n → Perm (Fin n)) (h : TriRot (adj n) σ)
    (hn : 8 ≤ n) (hg : n*n + 14 = 9*n + 12*g) : genus n = g := by
  have hrot : IsRot n σ := by
    intro v
    refine ⟨h.cyc v, ?_⟩
    ext u
    rw [Equiv.Perm.mem_support, h.supp]
    simp
  have hD := l1_card n (by omega)
  have hD' : (Nat.card (Dart n) : ℤ) + 3 * (n:ℤ) = (n:ℤ) * n + 2 := by exact_mod_cast hD
  have hg' : (n:ℤ) * n + 14 = 9 * n + 12 * g := by exact_mod_cast hg
  have hmemg : g ∈ {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
      2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)} := by
    refine ⟨σ, hrot, ?_⟩
    have hF := (l1_faces n σ hrot).2 h.tri
    have hF' : 3 * (faces n σ : ℤ) = (Nat.card (Dart n) : ℤ) := by exact_mod_cast hF
    omega
  refine le_antisymm (Nat.sInf_le hmemg) (le_csInf ⟨g, hmemg⟩ ?_)
  rintro g' ⟨τ, hτ, e⟩
  have hF := (l1_faces n τ hτ).1
  have hF' : 3 * (faces n τ : ℤ) ≤ (Nat.card (Dart n) : ℤ) := by exact_mod_cast hF
  omega

/-! ### Part 2 -/


lemma l2_del {V : Type} [DecidableEq V] (f : Perm V) {m p q : V} (h1 : f m = p) (h2 : f p = q)
    (hmp : m ≠ p) :
    (swap p q * f) m = q ∧ (swap p q * f) p = p ∧ ∀ a, a ≠ m → a ≠ p → (swap p q * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_left]
  · rw [Perm.mul_apply, h2, swap_apply_right]
  · intro a ham hap
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact ham (f.injective (e.trans h1.symm))
    · intro e; exact hap (f.injective (e.trans h2.symm))

lemma l2_ins {V : Type} [DecidableEq V] (f : Perm V) {y x w : V} (h1 : f y = x) (h2 : f w = w)
    (hyx : y ≠ x) (hwx : w ≠ x) :
    (swap w x * f) y = w ∧ (swap w x * f) w = x ∧ ∀ a, a ≠ y → a ≠ w → (swap w x * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_right]
  · rw [Perm.mul_apply, h2, swap_apply_left]
  · intro a hay haw
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact haw (f.injective (e.trans h2.symm))
    · intro e; exact hay (f.injective (e.trans h1.symm))

lemma l2_cyc {V : Type} [DecidableEq V] (f : Perm V) (hf : f.IsCycle) {y x w : V} (h1 : f y = x)
    (h2 : f w = w) (hyx : y ≠ x) (hwx : w ≠ x) : (swap w x * f).IsCycle := by
  obtain ⟨gy, gw, go⟩ := l2_ins f h1 h2 hyx hwx
  set g := swap w x * f with hg
  have hfx : f x ≠ x := fun e => hyx (f.injective (h1.trans e.symm))
  have hyw : y ≠ w := fun e => hwx (by rw [← h2, ← e, h1])
  have hxy : Perm.SameCycle g x y := by
    have : Perm.SameCycle g y (g (g y)) :=
      Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g y))
    rw [gy, gw] at this
    exact this.symm
  have step : ∀ b, b ≠ w → (Perm.SameCycle g x b ↔ Perm.SameCycle g x (f b)) := by
    intro b hb
    by_cases e : b = y
    · subst e
      rw [h1]
      exact ⟨fun _ => Perm.SameCycle.refl g x, fun _ => hxy⟩
    · rw [← go b e hb]
      exact Perm.sameCycle_apply_right.symm
  have mov : ∀ i : ℤ, (f ^ i) x ≠ w := by
    intro i e
    have h3 : (f ^ i) (f x) = (f ^ i) x := by
      have : f ((f ^ i) x) = (f ^ i) x := by rw [e, h2]
      rw [← Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Perm.mul_apply] at this
      exact this
    exact hfx ((f ^ i).injective h3)
  have all : ∀ i : ℤ, Perm.SameCycle g x ((f ^ i) x) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact Perm.SameCycle.refl g x
    | succ n ih =>
      rw [add_comm, zpow_one_add, Perm.mul_apply]
      exact (step _ (mov _)).1 ih
    | pred n ih =>
      have e : f ((f ^ (-(n:ℤ) - 1)) x) = (f ^ (-(n:ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      apply (step _ (mov _)).2
      rw [e]
      exact ih
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases hxw : x = y
    · exact hyx hxw.symm
    · rw [go x hxw hwx.symm] at e
      exact hfx e
  · intro b hb
    by_cases e : b = w
    · subst e
      have : Perm.SameCycle g b (g b) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g b)
      rw [gw] at this
      exact this.symm
    · have hfb : f b ≠ b := by
        by_cases e' : b = y
        · subst e'; rw [h1]; exact hyx.symm
        · rw [← go b e' e]; exact hb
      obtain ⟨i, hi⟩ := hf.sameCycle hfx hfb
      rw [← hi]
      exact all i

theorem flip_triRot {V : Type} [DecidableEq V] {G : V → V → Prop} {σ : V → Perm V}
    (h : TriRot G σ) (symm : ∀ a b, G a b → G b a) (irr : ∀ a, ¬ G a a)
    {x y u w : V} (hxy : G x y) (hu : σ y x = u) (hw : σ x y = w) (huw : u ≠ w) (hn : ¬ G u w)
    (hx : σ x w ≠ y) (hy : σ y u ≠ x) :
    TriRot (flipG G x y u w) (flipR σ x y u w) := by
  have hxy' : x ≠ y := fun e => irr x (e ▸ hxy)
  have hyx : G y x := symm _ _ hxy
  have hux : u ≠ x := by rw [← hu]; exact (h.supp y x).2 hyx
  have hwy : w ≠ y := by rw [← hw]; exact (h.supp x y).2 hxy
  have hGyu : G y u := by
    apply (h.supp y u).1
    rw [← hu]
    intro e
    exact (h.supp y x).2 hyx ((σ y).injective e)
  have hGxw : G x w := by
    apply (h.supp x w).1
    rw [← hw]
    intro e
    exact (h.supp x y).2 hxy ((σ x).injective e)
  have huy : u ≠ y := fun e => irr y (e ▸ hGyu)
  have hwx : w ≠ x := fun e => irr x (e ▸ hGxw)
  have swx : σ w x = y := by
    have := h.tri y x hyx; rwa [hw] at this
  have syw : σ y w = x := by
    have := h.tri x w hGxw; rwa [swx] at this
  have suy : σ u y = x := by
    have := h.tri x y hxy; rwa [hu] at this
  have sxu : σ x u = y := by
    have := h.tri y u hGyu; rwa [suy] at this
  have suw : σ u w = w := by
    by_contra c; exact hn ((h.supp u w).1 c)
  have swu : σ w u = u := by
    by_contra c; exact hn (symm _ _ ((h.supp w u).1 c))
  obtain ⟨X1, X2, X3⟩ := l2_del (σ x) sxu hw huy
  obtain ⟨Y1, Y2, Y3⟩ := l2_del (σ y) syw hu hwx
  obtain ⟨U1, U2, U3⟩ := l2_ins (σ u) suy suw hxy'.symm hwx
  obtain ⟨W1, W2, W3⟩ := l2_ins (σ w) swx swu hxy' huy
  have ex : flipR σ x y u w x = swap y w * σ x := by simp [flipR]
  have ey : flipR σ x y u w y = swap x u * σ y := by simp [flipR, hxy'.symm]
  have eu : flipR σ x y u w u = swap w x * σ u := by simp [flipR, hux, huy]
  have ew : flipR σ x y u w w = swap u y * σ w := by simp [flipR, hwx, hwy, huw.symm]
  have eo : ∀ v, v ≠ x → v ≠ y → v ≠ u → v ≠ w → flipR σ x y u w v = σ v := by
    intro v a b c d; simp [flipR, a, b, c, d]
  rw [← ex] at X1 X2 X3
  rw [← ey] at Y1 Y2 Y3
  rw [← eu] at U1 U2 U3
  rw [← ew] at W1 W2 W3
  have same : ∀ c b, ¬ (c = x ∧ (b = u ∨ b = y)) → ¬ (c = y ∧ (b = w ∨ b = x)) →
      ¬ (c = u ∧ (b = y ∨ b = w)) → ¬ (c = w ∧ (b = x ∨ b = u)) →
      flipR σ x y u w c b = σ c b := by
    intro c b n1 n2 n3 n4
    by_cases c1 : c = x
    · subst c1
      exact X3 b (fun e => n1 ⟨rfl, Or.inl e⟩) (fun e => n1 ⟨rfl, Or.inr e⟩)
    by_cases c2 : c = y
    · subst c2
      exact Y3 b (fun e => n2 ⟨rfl, Or.inl e⟩) (fun e => n2 ⟨rfl, Or.inr e⟩)
    by_cases c3 : c = u
    · subst c3
      exact U3 b (fun e => n3 ⟨rfl, Or.inl e⟩) (fun e => n3 ⟨rfl, Or.inr e⟩)
    by_cases c4 : c = w
    · subst c4
      exact W3 b (fun e => n4 ⟨rfl, Or.inl e⟩) (fun e => n4 ⟨rfl, Or.inr e⟩)
    rw [eo c c1 c2 c3 c4]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases c1 : v = x
    · subst c1
      rw [ex, ← hw]
      exact (h.cyc v).swap_mul ((h.supp v y).2 hxy) (by rw [hw]; exact hx)
    by_cases c2 : v = y
    · subst c2
      rw [ey, ← hu]
      exact (h.cyc v).swap_mul ((h.supp v x).2 hyx) (by rw [hu]; exact hy)
    by_cases c3 : v = u
    · subst c3
      rw [eu]
      exact l2_cyc (σ v) (h.cyc v) suy suw hxy'.symm hwx
    by_cases c4 : v = w
    · subst c4
      rw [ew]
      exact l2_cyc (σ v) (h.cyc v) swx swu hxy' huy
    rw [eo v c1 c2 c3 c4]; exact h.cyc v
  · intro v a
    unfold flipG
    by_cases c1 : v = x
    · subst v
      by_cases a1 : a = u
      · subst a
        rw [X1]
        have : G x u := (h.supp x u).1 (by rw [sxu]; exact huy.symm)
        simp [this, huw.symm, huy, hux, hux.symm, hwx.symm, hxy']
      by_cases a2 : a = y
      · subst a
        rw [X2]
        simp [hux.symm, hwx.symm]
      rw [X3 a a1 a2, h.supp]
      simp [a2, hxy', hux.symm, hwx.symm]
    by_cases c2 : v = y
    · subst v
      by_cases a1 : a = w
      · subst a
        rw [Y1]
        have : G y w := (h.supp y w).1 (by rw [syw]; exact hwx.symm)
        simp [this, huw, hwx, hxy'.symm, huy.symm]
      by_cases a2 : a = x
      · subst a
        rw [Y2]
        simp [hxy'.symm, huy.symm, hwy.symm]
      rw [Y3 a a1 a2, h.supp]
      simp [a2, hxy'.symm, huy.symm, hwy.symm]
    by_cases c3 : v = u
    · subst v
      by_cases a1 : a = y
      · subst a
        rw [U1]
        have : G u y := symm _ _ hGyu
        simp [this, hwy, hux, huy]
      by_cases a2 : a = w
      · subst a
        rw [U2]
        simp [hwx.symm]
      rw [U3 a a1 a2, h.supp]
      simp [a2, hux, huy, huw]
    by_cases c4 : v = w
    · subst v
      by_cases a1 : a = x
      · subst a
        rw [W1]
        have : G w x := symm _ _ hGxw
        simp [this, hux, hwx, hwy]
      by_cases a2 : a = u
      · subst a
        rw [W2]
        simp [huy.symm]
      rw [W3 a a1 a2, h.supp]
      simp [a2, hwx, hwy, huw.symm]
    rw [eo v c1 c2 c3 c4, h.supp]
    simp [c1, c2, c3, c4]
  · intro a b hab
    rcases hab with ⟨hG, n1, n2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · rw [W2, Y1]
    · rw [U2, X1]
    by_cases s1 : a = u ∧ b = x
    · obtain ⟨e1, e2⟩ := s1; rw [e1, e2, X1, W1]
    by_cases s2 : a = w ∧ b = y
    · obtain ⟨e1, e2⟩ := s2; rw [e1, e2, Y1, U1]
    by_cases s3 : a = y ∧ b = u
    · obtain ⟨e1, e2⟩ := s3; rw [e1, e2, U1, W2]
    by_cases s4 : a = x ∧ b = w
    · obtain ⟨e1, e2⟩ := s4; rw [e1, e2, W1, U2]
    have hab : a ≠ b := fun e => irr b (e ▸ hG)
    have e1 : flipR σ x y u w b a = σ b a := by
      apply same
      · rintro ⟨c, e | e⟩
        · exact s1 ⟨e, c⟩
        · exact n2 ⟨e, c⟩
      · rintro ⟨c, e | e⟩
        · exact s2 ⟨e, c⟩
        · exact n1 ⟨e, c⟩
      · rintro ⟨c, e | e⟩
        · exact s3 ⟨e, c⟩
        · exact hn (by rw [← c, ← e]; exact symm _ _ hG)
      · rintro ⟨c, e | e⟩
        · exact s4 ⟨e, c⟩
        · exact hn (by rw [← c, ← e]; exact hG)
    have t := h.tri a b hG
    rw [e1]
    generalize σ b a = c at t ⊢
    rw [same c b]
    · exact t
    · rintro ⟨rfl, e | e⟩
      · rw [e, sxu] at t; exact s3 ⟨t.symm, e⟩
      · rw [e, hw] at t; exact s2 ⟨t.symm, e⟩
    · rintro ⟨rfl, e | e⟩
      · rw [e, syw] at t; exact s4 ⟨t.symm, e⟩
      · rw [e, hu] at t; exact s1 ⟨t.symm, e⟩
    · rintro ⟨rfl, e | e⟩
      · rw [e, suy] at t; exact n1 ⟨t.symm, e⟩
      · rw [e, suw] at t; exact hab (t.symm.trans e.symm)
    · rintro ⟨rfl, e | e⟩
      · rw [e, swx] at t; exact n2 ⟨t.symm, e⟩
      · rw [e, swu] at t; exact hab (t.symm.trans e.symm)

/-! ### Part 3 -/


private def l3_G (s x : ℕ) : Prop :=
  inT s (phiN s x) ∧ phiN s (phiN s (phiN s x)) = x ∧
    (x + phiN s x + phiN s (phiN s x)) % (12*s+8) = 0

lemma l3_cyc (s a b c : ℕ) (hab : phiN s a = b) (hbc : phiN s b = c) (hca : phiN s c = a)
    (ha : inT s a) (hb : inT s b) (hc : inT s c)
    (hsum : a+b+c = 12*s+8 ∨ a+b+c = 2*(12*s+8)) (x : ℕ) (h : x = a ∨ x = b ∨ x = c) :
    l3_G s x := by
  have hm : (a+b+c) % (12*s+8) = 0 := by
    rcases hsum with h | h
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]
  unfold l3_G
  rcases h with h | h | h
  · rw [h, hab, hbc, hca]
    exact ⟨hb, rfl, hm⟩
  · rw [h, hbc, hca, hab]
    refine ⟨hc, rfl, ?_⟩
    rw [show b+c+a = a+b+c by omega]
    exact hm
  · rw [h, hca, hab, hbc]
    refine ⟨ha, rfl, ?_⟩
    rw [show c+a+b = a+b+c by omega]
    exact hm

lemma l3_c1 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 6 ∨ x = 9*s+4 ∨ x = 3*s-2) : l3_G s x := by
  refine l3_cyc s 6 (9*s+4) (3*s-2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c2 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 12*s+2 ∨ x = 9*s+9 ∨ x = 3*s+5) : l3_G s x := by
  refine l3_cyc s (12*s+2) (9*s+9) (3*s+5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c3 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 3 ∨ x = 6*s ∨ x = 6*s+5) : l3_G s x := by
  refine l3_cyc s 3 (6*s) (6*s+5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c4 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 3*s-1 ∨ x = 3*s+1 ∨ x = 6*s+8) : l3_G s x := by
  refine l3_cyc s (3*s-1) (3*s+1) (6*s+8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c5 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 3*s+2 ∨ x = 3*s+4 ∨ x = 6*s+2) : l3_G s x := by
  refine l3_cyc s (3*s+2) (3*s+4) (6*s+2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c6 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 6*s+3 ∨ x = 9*s+6 ∨ x = 9*s+7) : l3_G s x := by
  refine l3_cyc s (6*s+3) (9*s+6) (9*s+7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_c7 (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (h : x = 6*s+4 ∨ x = 6*s+6 ∨ x = 12*s+6) : l3_G s x := by
  refine l3_cyc s (6*s+4) (6*s+6) (12*s+6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)]
  iterate 3
    · unfold inT; omega
  omega

lemma l3_f1 (s : ℕ) (hs : 3 ≤ s) (j : ℕ) (hj : j+2 ≤ s) (x : ℕ)
    (h : x = 6*s+9+3*j ∨ x = 3*j+2 ∨ x = 6*s-3-6*j) : l3_G s x := by
  refine l3_cyc s (6*s+9+3*j) (3*j+2) (6*s-3-6*j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)] <;> omega
  iterate 3
    · unfold inT; omega
  omega

lemma l3_f2 (s : ℕ) (hs : 3 ≤ s) (j : ℕ) (hj : j+2 ≤ s) (x : ℕ)
    (h : x = 9*s+10+3*j ∨ x = 12*s-1-6*j ∨ x = 3*s+7+3*j) : l3_G s x := by
  refine l3_cyc s (9*s+10+3*j) (12*s-1-6*j) (3*s+7+3*j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)] <;> omega
  iterate 3
    · unfold inT; omega
  omega

lemma l3_f3 (s : ℕ) (hs : 3 ≤ s) (j : ℕ) (hj : j+3 ≤ s) (x : ℕ)
    (h : x = 9*s+12+3*j ∨ x = 12*s-4-6*j ∨ x = 3*s+8+3*j) : l3_G s x := by
  refine l3_cyc s (9*s+12+3*j) (12*s-4-6*j) (3*s+8+3*j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)] <;> omega
  iterate 3
    · unfold inT; omega
  omega

lemma l3_f4 (s : ℕ) (hs : 3 ≤ s) (j : ℕ) (hj : j+3 ≤ s) (x : ℕ)
    (h : x = 6*s+10+3*j ∨ x = 6*s-6-6*j ∨ x = 4+3*j) : l3_G s x := by
  refine l3_cyc s (6*s+10+3*j) (6*s-6-6*j) (4+3*j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x h
  iterate 3
    · unfold phiN
      repeat rw [if_neg (by omega)]
      rw [if_pos (by omega)] <;> omega
  iterate 3
    · unfold inT; omega
  omega

theorem phi_facts (s : ℕ) (hs : 3 ≤ s) (x : ℕ) (hx : inT s x) :
    inT s (phiN s x) ∧ phiN s (phiN s (phiN s x)) = x ∧
      (x + phiN s x + phiN s (phiN s x)) % (12*s+8) = 0 := by
  change l3_G s x
  unfold inT at hx
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · by_cases a1 : 6*s+9 ≤ x ∧ x ≤ 9*s+3
    · exact l3_f1 s hs ((x-6*s-9)/3) (by omega) x (by omega)
    by_cases a2 : 9*s+12 ≤ x ∧ x ≤ 12*s+3
    · exact l3_f3 s hs ((x-9*s-12)/3) (by omega) x (by omega)
    by_cases a3 : x % 2 = 1 ∧ 9 ≤ x ∧ x ≤ 6*s-3
    · exact l3_f1 s hs ((6*s-3-x)/6) (by omega) x (by omega)
    by_cases a4 : x % 2 = 0 ∧ 12 ≤ x ∧ x ≤ 6*s-6
    · exact l3_f4 s hs ((6*s-6-x)/6) (by omega) x (by omega)
    have c : x = 6 ∨ x = 3 ∨ x = 6*s ∨ x = 6*s+3 ∨ x = 9*s+6 ∨ x = 6*s+6 ∨ x = 12*s+6 ∨
        x = 9*s+9 := by omega
    rcases c with c | c | c | c | c | c | c | c
    · exact l3_c1 s hs x (by omega)
    · exact l3_c3 s hs x (by omega)
    · exact l3_c3 s hs x (by omega)
    · exact l3_c6 s hs x (by omega)
    · exact l3_c6 s hs x (by omega)
    · exact l3_c7 s hs x (by omega)
    · exact l3_c7 s hs x (by omega)
    · exact l3_c2 s hs x (by omega)
  · by_cases a1 : 4 ≤ x ∧ x ≤ 3*s-5
    · exact l3_f4 s hs ((x-4)/3) (by omega) x (by omega)
    by_cases a2 : 3*s+7 ≤ x ∧ x ≤ 6*s+1
    · exact l3_f2 s hs ((x-3*s-7)/3) (by omega) x (by omega)
    by_cases a3 : 6*s+10 ≤ x ∧ x ≤ 9*s+1
    · exact l3_f4 s hs ((x-6*s-10)/3) (by omega) x (by omega)
    by_cases a4 : 9*s+10 ≤ x ∧ x ≤ 12*s+4
    · exact l3_f2 s hs ((x-9*s-10)/3) (by omega) x (by omega)
    have c : x = 3*s-2 ∨ x = 3*s+1 ∨ x = 3*s+4 ∨ x = 6*s+4 ∨ x = 9*s+4 ∨ x = 9*s+7 := by omega
    rcases c with c | c | c | c | c | c
    · exact l3_c1 s hs x (by omega)
    · exact l3_c4 s hs x (by omega)
    · exact l3_c5 s hs x (by omega)
    · exact l3_c7 s hs x (by omega)
    · exact l3_c1 s hs x (by omega)
    · exact l3_c6 s hs x (by omega)
  · by_cases a1 : 2 ≤ x ∧ x ≤ 3*s-4
    · exact l3_f1 s hs ((x-2)/3) (by omega) x (by omega)
    by_cases a2 : 3*s+8 ≤ x ∧ x ≤ 6*s-1
    · exact l3_f3 s hs ((x-3*s-8)/3) (by omega) x (by omega)
    by_cases a3 : x % 2 = 1 ∧ 6*s+11 ≤ x ∧ x ≤ 12*s-1
    · exact l3_f2 s hs ((12*s-1-x)/6) (by omega) x (by omega)
    by_cases a4 : x % 2 = 0 ∧ 6*s+14 ≤ x ∧ x ≤ 12*s-4
    · exact l3_f3 s hs ((12*s-4-x)/6) (by omega) x (by omega)
    have c : x = 3*s-1 ∨ x = 3*s+2 ∨ x = 3*s+5 ∨ x = 6*s+2 ∨ x = 6*s+5 ∨ x = 6*s+8 ∨
        x = 12*s+2 := by omega
    rcases c with c | c | c | c | c | c | c
    · exact l3_c4 s hs x (by omega)
    · exact l3_c5 s hs x (by omega)
    · exact l3_c2 s hs x (by omega)
    · exact l3_c5 s hs x (by omega)
    · exact l3_c3 s hs x (by omega)
    · exact l3_c4 s hs x (by omega)
    · exact l3_c2 s hs x (by omega)

/-! ### Part 4 -/


theorem l4_c1 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 2) (h2 : 3*s+5 ≤ x) (h3 : x ≤ 6*s-1)
    (hy : 6*s+1-x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c2 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 0) (h2 : 9*s+12 ≤ x) (h3 : x ≤ 12*s+6)
    (hy : 2*x-18*s-15 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c3 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 6 = 5) (h2 : 6*s+11 ≤ x) (h3 : x ≤ 12*s-1)
    (hy : (6*s+7+x)/2 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c4 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 1) (h2 : 4 ≤ x) (h3 : x ≤ 3*s-2)
    (hy : 6*s+3+2*x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c5 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 6 = 3) (h2 : 9 ≤ x) (h3 : x ≤ 6*s-3)
    (hy : (6*s+5+x)/2 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c6 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 1) (h2 : 6*s+7 ≤ x) (h3 : x ≤ 9*s+1)
    (hy : 18*s+11-x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c7 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 2) (h2 : 5 ≤ x) (h3 : x ≤ 3*s-4)
    (hy : 6*s+4+2*x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c8 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 6 = 0) (h2 : 12 ≤ x) (h3 : x ≤ 6*s-6)
    (hy : (6*s+4+x)/2 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c9 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 0) (h2 : 6*s+9 ≤ x) (h3 : x ≤ 9*s)
    (hy : 18*s+12-x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c10 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 1) (h2 : 3*s+7 ≤ x) (h3 : x ≤ 6*s-2)
    (hy : 2*x-6*s-2 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c11 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 6 = 2) (h2 : 6*s+14 ≤ x) (h3 : x ≤ 12*s-4)
    (hy : (x-6*s-6)/2 = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

theorem l4_c12 (s x y : ℕ) (hs : 3 ≤ s) (h1 : x % 3 = 1) (h2 : 9*s+13 ≤ x) (h3 : x ≤ 12*s+4)
    (hy : 18*s+14-x = y) : phiN s (12*s+8 - x) = y := by
  unfold phiN
  repeat refine (if_neg (by omega)).trans ?_
  exact (if_pos (by omega)).trans (by omega)

private def l4_P (s : ℕ) (rho : Perm (V s)) (n : ℕ) : Prop := rho.SameCycle (.inr false) (pt s n)

theorem l4_val (s n : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (hn : n < 12*s+8) :
    rho (pt s n) = if n = 6*s+1 then .inr false else if n = 3 then .inr true
      else if n = 0 ∨ n = 1 ∨ n = 12*s+7 then pt s n else pt s (phiN s (12*s+8 - n)) := by
  rw [hrho]
  simp only [pt, rhoF, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

theorem l4_step (s : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (x y : ℕ)
    (h1 : x ≠ 6*s+1) (h2 : x ≠ 3) (h3 : 2 ≤ x) (h4 : x ≤ 12*s+6)
    (hy : phiN s (12*s+8 - x) = y) (hP : l4_P s rho x) : l4_P s rho y := by
  have e : rho (pt s x) = pt s y := by
    rw [l4_val s x rho hrho (by omega), if_neg h1, if_neg h2, if_neg (by omega), hy]
  unfold l4_P at hP ⊢
  rw [← e]
  exact Equiv.Perm.sameCycle_apply_right.2 hP

/-- the ascending ladder, two steps per rung -/
theorem l4_up (s : ℕ) (hs : 3 ≤ s) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v)
    (h0 : l4_P s rho (6*s+7)) : ∀ i, i ≤ s-2 → l4_P s rho (6*s+7+3*i) := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have a := l4_step s rho hrho _ (12*s+4-3*i) (by omega) (by omega) (by omega) (by omega)
      (l4_c6 s _ _ hs (by omega) (by omega) (by omega) (by omega)) (ih (by omega))
    exact l4_step s rho hrho _ (6*s+7+3*(i+1)) (by omega) (by omega) (by omega) (by omega)
      (l4_c12 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a

/-- one rung of the descending ladder: ten steps from `3j+2` to `3j-1` -/
theorem l4_rung (s j : ℕ) (hs : 3 ≤ s) (hj : 1 ≤ j) (hj' : j ≤ s-2) (rho : Perm (V s))
    (hrho : ∀ v, rho v = rhoF s v) (h : l4_P s rho (3*j+2)) :
    l4_P s rho (6*s+8+6*j) ∧ l4_P s rho (3*j+1) ∧ l4_P s rho (6*s+5+6*j) ∧ l4_P s rho (6*s+6+3*j) ∧
    l4_P s rho (12*s+6-3*j) ∧ l4_P s rho (6*s-3-6*j) ∧ l4_P s rho (6*s+1-3*j) ∧ l4_P s rho (6*s-6*j) ∧
    l4_P s rho (6*s+2-3*j) ∧ l4_P s rho (3*j-1) := by
  have a0 := l4_step s rho hrho _ (6*s+8+6*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c7 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h
  have a1 := l4_step s rho hrho _ (3*j+1) (by omega) (by omega) (by omega) (by omega)
    (l4_c11 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a0
  have a2 := l4_step s rho hrho _ (6*s+5+6*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c4 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a1
  have a3 := l4_step s rho hrho _ (6*s+6+3*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c3 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a2
  have a4 := l4_step s rho hrho _ (12*s+6-3*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c9 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a3
  have a5 := l4_step s rho hrho _ (6*s-3-6*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c2 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a4
  have a6 := l4_step s rho hrho _ (6*s+1-3*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c5 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a5
  have a7 := l4_step s rho hrho _ (6*s-6*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c10 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a6
  have a8 := l4_step s rho hrho _ (6*s+2-3*j) (by omega) (by omega) (by omega) (by omega)
    (l4_c8 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a7
  have a9 := l4_step s rho hrho _ (3*j-1) (by omega) (by omega) (by omega) (by omega)
    (l4_c1 s _ _ hs (by omega) (by omega) (by omega) (by omega)) a8
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

theorem l4_down (s : ℕ) (hs : 3 ≤ s) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v)
    (h0 : l4_P s rho (3*s-4)) : ∀ i, i ≤ s-2 → l4_P s rho (3*(s-2-i)+2) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [show 3*(s-2-0)+2 = 3*s-4 by omega]
    exact h0
  | succ i ih =>
    intro hi
    have h := (l4_rung s (s-2-i) hs (by omega) (by omega) rho hrho (ih (by omega))).2.2.2.2.2.2.2.2.2
    rw [show 3*(s-2-(i+1))+2 = 3*(s-2-i)-1 by omega]
    exact h

theorem rho_connected (s : ℕ) (hs : 3 ≤ s) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) :
    ∀ v : V s, rho v ≠ v → rho.SameCycle (.inr false) v := by
  have hA : l4_P s rho (6*s+7) := by
    have e : rho (.inr false) = pt s (6*s+7) := by rw [hrho]; rfl
    unfold l4_P
    rw [← e]
    exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have hup := l4_up s hs rho hrho hA
  have h9s1 : l4_P s rho (9*s+1) := by
    have h := hup (s-2) le_rfl
    rwa [show 6*s+7+3*(s-2) = 9*s+1 by omega] at h
  have h9s10 : l4_P s rho (9*s+10) := l4_step s rho hrho _ (9*s+10) (by omega) (by omega) (by omega) (by omega)
    (l4_c6 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h9s1
  have h6 : l4_P s rho (6) := l4_step s rho hrho (9*s+10) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s10
  have h9s9 : l4_P s rho (9*s+9) := l4_step s rho hrho (6) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6
  have h3s1 : l4_P s rho (3*s+1) := l4_step s rho hrho (9*s+9) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s9
  have h6s3 : l4_P s rho (6*s+3) := l4_step s rho hrho (3*s+1) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h3s1
  have h3 : l4_P s rho (3) := l4_step s rho hrho (6*s+3) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s3
  have hB : rho.SameCycle (.inr false) (.inr true) := by
    have e : rho (pt s 3) = .inr true := by
      rw [l4_val s 3 rho hrho (by omega), if_neg (by omega), if_pos rfl]
    rw [← e]
    exact Equiv.Perm.sameCycle_apply_right.2 h3
  have h12s5 : l4_P s rho (12*s+5) := by
    have e : rho (.inr true) = pt s (12*s+5) := by rw [hrho]; rfl
    unfold l4_P
    rw [← e]
    exact Equiv.Perm.sameCycle_apply_right.2 hB
  have h6s : l4_P s rho (6*s) := l4_step s rho hrho (12*s+5) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h12s5
  have h3sm1 : l4_P s rho (3*s-1) := l4_step s rho hrho (6*s) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s
  have h3s5 : l4_P s rho (3*s+5) := l4_step s rho hrho (3*s-1) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h3sm1
  have htop : l4_P s rho (3*s-4) := l4_step s rho hrho _ (3*s-4) (by omega) (by omega) (by omega) (by omega)
    (l4_c1 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h3s5
  have hdown := l4_down s hs rho hrho htop
  have h2 : l4_P s rho 2 := by
    have h5 := hdown (s-3) (by omega)
    rw [show 3*(s-2-(s-3))+2 = 3*1+2 by omega] at h5
    exact (l4_rung s 1 hs le_rfl (by omega) rho hrho h5).2.2.2.2.2.2.2.2.2
  have h6s4 : l4_P s rho (6*s+4) := l4_step s rho hrho (2) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h2
  have h6s6 : l4_P s rho (6*s+6) := l4_step s rho hrho (6*s+4) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s4
  have h3s2 : l4_P s rho (3*s+2) := l4_step s rho hrho (6*s+6) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s6
  have h9s7 : l4_P s rho (9*s+7) := l4_step s rho hrho (3*s+2) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h3s2
  have h6s8 : l4_P s rho (6*s+8) := l4_step s rho hrho (9*s+7) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s7
  have h6s5 : l4_P s rho (6*s+5) := l4_step s rho hrho (6*s+8) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s8
  have h9s6 : l4_P s rho (9*s+6) := l4_step s rho hrho (6*s+5) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s5
  have h3s4 : l4_P s rho (3*s+4) := l4_step s rho hrho (9*s+6) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s6
  have h3sm2 : l4_P s rho (3*s-2) := l4_step s rho hrho (3*s+4) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h3s4
  have h12s1 : l4_P s rho (12*s-1) := l4_step s rho hrho (3*s-2) _ (by omega) (by omega) (by omega) (by omega)
    (l4_c4 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h3sm2
  have h9s3 : l4_P s rho (9*s+3) := l4_step s rho hrho (12*s-1) _ (by omega) (by omega) (by omega) (by omega)
    (l4_c3 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h12s1
  have h12s2 : l4_P s rho (12*s+2) := l4_step s rho hrho (9*s+3) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s3
  have h9s4 : l4_P s rho (9*s+4) := l4_step s rho hrho (12*s+2) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h12s2
  have h6s2 : l4_P s rho (6*s+2) := l4_step s rho hrho (9*s+4) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h9s4
  have h12s6 : l4_P s rho (12*s+6) := l4_step s rho hrho (6*s+2) _ (by omega) (by omega) (by omega) (by omega)
    (by unfold phiN; (repeat refine (if_neg (by omega)).trans ?_); exact (if_pos (by omega)).trans (by omega)) h6s2
  have h6sm3 : l4_P s rho (6*s-3) := l4_step s rho hrho (12*s+6) _ (by omega) (by omega) (by omega) (by omega)
    (l4_c2 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h12s6
  have h6s1 : l4_P s rho (6*s+1) := l4_step s rho hrho (6*s-3) _ (by omega) (by omega) (by omega) (by omega)
    (l4_c5 s _ _ hs (by omega) (by omega) (by omega) (by omega)) h6sm3
  have hr : ∀ j, 1 ≤ j → j ≤ s-2 → _ := fun j hj hj' =>
    l4_rung s j hs hj hj' rho hrho (by
      have h := hdown (s-2-j) (by omega)
      rwa [show 3*(s-2-(s-2-j))+2 = 3*j+2 by omega] at h)
  have hr0 : ∀ j, 1 ≤ j → j ≤ s-2 → l4_P s rho (3*j+2) := fun j hj hj' => by
    have h := hdown (s-2-j) (by omega)
    rwa [show 3*(s-2-(s-2-j))+2 = 3*j+2 by omega] at h
  have h12 : ∀ i, i ≤ s-3 → l4_P s rho (12*s+4-3*i) := fun i hi =>
    l4_step s rho hrho _ (12*s+4-3*i) (by omega) (by omega) (by omega) (by omega)
      (l4_c6 s _ _ hs (by omega) (by omega) (by omega) (by omega)) (hup i (by omega))
  have hall : ∀ n, 2 ≤ n → n ≤ 12*s+6 → l4_P s rho n := by
    intro n hn hn'
    have h3c : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3c with m | m | m
    ·
      by_cases c : n % 6 = 3 ∧ 9 ≤ n ∧ n ≤ 6*s-9
      · have h := (hr ((6*s-3-n)/6) (by omega) (by omega)).2.2.2.2.2.1
        rwa [show 6*s-3-6*((6*s-3-n)/6) = n by omega] at h
      by_cases c : n % 6 = 0 ∧ 12 ≤ n ∧ n ≤ 6*s-6
      · have h := (hr ((6*s-n)/6) (by omega) (by omega)).2.2.2.2.2.2.2.1
        rwa [show 6*s-6*((6*s-n)/6) = n by omega] at h
      by_cases c : 6*s+9 ≤ n ∧ n ≤ 9*s
      · have h := (hr ((n-6*s-6)/3) (by omega) (by omega)).2.2.2.1
        rwa [show 6*s+6+3*((n-6*s-6)/3) = n by omega] at h
      by_cases c : 9*s+12 ≤ n ∧ n ≤ 12*s+3
      · have h := (hr ((12*s+6-n)/3) (by omega) (by omega)).2.2.2.2.1
        rwa [show 12*s+6-3*((12*s+6-n)/3) = n by omega] at h
      have key : n = 3 ∨ n = 6 ∨ n = 6*s-3 ∨ n = 6*s ∨ n = 6*s+3 ∨ n = 6*s+6 ∨ n = 9*s+3 ∨ n = 9*s+6 ∨ n = 9*s+9 ∨ n = 12*s+6 := by omega
      rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h6
      · exact h6sm3
      · exact h6s
      · exact h6s3
      · exact h6s6
      · exact h9s3
      · exact h9s6
      · exact h9s9
      · exact h12s6
    ·
      by_cases c : 4 ≤ n ∧ n ≤ 3*s-5
      · have h := (hr ((n-1)/3) (by omega) (by omega)).2.1
        rwa [show 3*((n-1)/3)+1 = n by omega] at h
      by_cases c : 3*s+7 ≤ n ∧ n ≤ 6*s-2
      · have h := (hr ((6*s+1-n)/3) (by omega) (by omega)).2.2.2.2.2.2.1
        rwa [show 6*s+1-3*((6*s+1-n)/3) = n by omega] at h
      by_cases c : 6*s+7 ≤ n ∧ n ≤ 9*s+1
      · have h := hup ((n-6*s-7)/3) (by omega)
        rwa [show 6*s+7+3*((n-6*s-7)/3) = n by omega] at h
      by_cases c : 9*s+13 ≤ n ∧ n ≤ 12*s+4
      · have h := h12 ((12*s+4-n)/3) (by omega)
        rwa [show 12*s+4-3*((12*s+4-n)/3) = n by omega] at h
      have key : n = 3*s-2 ∨ n = 3*s+1 ∨ n = 3*s+4 ∨ n = 6*s+1 ∨ n = 6*s+4 ∨ n = 6*s+7 ∨ n = 9*s+4 ∨ n = 9*s+7 ∨ n = 9*s+10 := by omega
      rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3sm2
      · exact h3s1
      · exact h3s4
      · exact h6s1
      · exact h6s4
      · exact hA
      · exact h9s4
      · exact h9s7
      · exact h9s10
    ·
      by_cases c : 5 ≤ n ∧ n ≤ 3*s-4
      · have h := hr0 ((n-2)/3) (by omega) (by omega)
        rwa [show 3*((n-2)/3)+2 = n by omega] at h
      by_cases c : 3*s+8 ≤ n ∧ n ≤ 6*s-1
      · have h := (hr ((6*s+2-n)/3) (by omega) (by omega)).2.2.2.2.2.2.2.2.1
        rwa [show 6*s+2-3*((6*s+2-n)/3) = n by omega] at h
      by_cases c : n % 6 = 5 ∧ 6*s+11 ≤ n ∧ n ≤ 12*s-7
      · have h := (hr ((n-6*s-5)/6) (by omega) (by omega)).2.2.1
        rwa [show 6*s+5+6*((n-6*s-5)/6) = n by omega] at h
      by_cases c : n % 6 = 2 ∧ 6*s+14 ≤ n ∧ n ≤ 12*s-4
      · have h := (hr ((n-6*s-8)/6) (by omega) (by omega)).1
        rwa [show 6*s+8+6*((n-6*s-8)/6) = n by omega] at h
      have key : n = 2 ∨ n = 3*s-1 ∨ n = 3*s+2 ∨ n = 3*s+5 ∨ n = 6*s+2 ∨ n = 6*s+5 ∨ n = 6*s+8 ∨ n = 12*s-1 ∨ n = 12*s+2 ∨ n = 12*s+5 := by omega
      rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2
      · exact h3sm1
      · exact h3s2
      · exact h3s5
      · exact h6s2
      · exact h6s5
      · exact h6s8
      · exact h12s1
      · exact h12s2
      · exact h12s5
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  intro v hv
  rcases v with a | b
  · have hlt := ZMod.val_lt a
    have e : pt s a.val = .inl a := by rw [pt, ZMod.natCast_zmod_val]
    by_cases c : a.val = 0 ∨ a.val = 1 ∨ a.val = 12*s+7
    · refine absurd ?_ hv
      rw [← e, l4_val s _ rho hrho hlt, if_neg (by omega), if_neg (by omega), if_pos c]
    · rw [← e]
      exact hall _ (by omega) (by omega)
  · cases b
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact hB

/-! ### Part 5 -/


lemma l5_val (s k : ℕ) (hk : k < 12*s+8) : ((k : ℕ) : ZMod (12*s+8)).val = k :=
  ZMod.val_natCast_of_lt hk

lemma l5_img (s : ℕ) (hs : 3 ≤ s) (h3 : ∀ x, inT s x → inT s (phiN s x)) (x : ZMod (12*s+8)) :
    (x.val = 6*s+1 ∧ rhoF s (.inl x) = .inr false) ∨
    (x.val = 3 ∧ rhoF s (.inl x) = .inr true) ∨
    ((x.val = 0 ∨ x.val = 1 ∨ x.val = 12*s+7) ∧ rhoF s (.inl x) = .inl x) ∨
    (x.val ≠ 6*s+1 ∧ x.val ≠ 3 ∧ inT s (12*s+8 - x.val) ∧
      ∃ z : ZMod (12*s+8), rhoF s (.inl x) = .inl z ∧ inT s z.val ∧
        z.val = phiN s (12*s+8 - x.val)) := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  have hlt : x.val < 12*s+8 := ZMod.val_lt x
  by_cases a : x.val = 6*s+1
  · left; exact ⟨a, by simp only [rhoF]; rw [if_pos a]⟩
  by_cases b : x.val = 3
  · right; left; exact ⟨b, by simp only [rhoF]; rw [if_neg a, if_pos b]⟩
  by_cases c : x.val = 0 ∨ x.val = 1 ∨ x.val = 12*s+7
  · right; right; left; exact ⟨c, by simp only [rhoF]; rw [if_neg a, if_neg b, if_pos c]⟩
  right; right; right
  have hT : inT s (12*s+8 - x.val) := by unfold inT; omega
  have hy := h3 _ hT
  have hylt : phiN s (12*s+8 - x.val) < 12*s+8 := by
    have := hy.2.1
    omega
  have hv := l5_val s _ hylt
  refine ⟨a, b, hT, ((phiN s (12*s+8 - x.val) : ℕ) : ZMod (12*s+8)),
    by simp only [rhoF]; rw [if_neg a, if_neg b, if_neg c], ?_, hv⟩
  rw [hv]; exact hy

lemma l5_apex (s : ℕ) (b : Bool) : ∃ w : ZMod (12*s+8), rhoF s (.inr b) = .inl w ∧
    w.val = (if b then 12*s+5 else 6*s+7) := by
  cases b
  · exact ⟨_, rfl, l5_val s _ (by omega)⟩
  · exact ⟨_, rfl, l5_val s _ (by omega)⟩

lemma l5_mixed (s : ℕ) (hs : 3 ≤ s) (h3 : ∀ x, inT s x → inT s (phiN s x))
    (x : ZMod (12*s+8)) (c : Bool) : rhoF s (.inl x) ≠ rhoF s (.inr c) := by
  intro h
  obtain ⟨w, hw, hwv⟩ := l5_apex s c
  rw [hw] at h
  have hwn : ¬ inT s w.val ∧ w.val ≠ 0 ∧ w.val ≠ 1 ∧ w.val ≠ 12*s+7 := by
    unfold inT
    cases c <;> simp at hwv <;> omega
  rcases l5_img s hs h3 x with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hx, e⟩ | ⟨_, _, _, z, e, hz, _⟩
  · rw [e] at h; cases h
  · rw [e] at h; cases h
  · rw [e] at h
    have := congrArg ZMod.val (Sum.inl.inj h)
    omega
  · rw [e] at h
    rw [Sum.inl.inj h] at hz
    exact hwn.1 hz

theorem exists_rho (s : ℕ) (hs : 3 ≤ s)
    (phi_facts : ∀ x, inT s x → inT s (phiN s x) ∧ phiN s (phiN s (phiN s x)) = x ∧
      (x + phiN s x + phiN s (phiN s x)) % (12*s+8) = 0) :
    ∃ rho : Perm (V s), ∀ v, rho v = rhoF s v := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  have h3 : ∀ x, inT s x → inT s (phiN s x) := fun x hx => (phi_facts x hx).1
  have inj : Function.Injective (rhoF s) := by
    intro v w h
    rcases v with x | b <;> rcases w with y | c
    · have hxl : x.val < 12*s+8 := ZMod.val_lt x
      have hyl : y.val < 12*s+8 := ZMod.val_lt y
      have key : x.val = y.val → (Sum.inl x : V s) = Sum.inl y := fun e => by
        rw [ZMod.val_injective _ e]
      rcases l5_img s hs h3 x with ⟨hx, e⟩ | ⟨hx, e⟩ | ⟨hx, e⟩ | ⟨_, _, hx, z, e, hz, hzv⟩ <;>
      rcases l5_img s hs h3 y with ⟨hy, f⟩ | ⟨hy, f⟩ | ⟨hy, f⟩ | ⟨_, _, hy, z', f, hz', hzv'⟩ <;>
      rw [e, f] at h
      · exact key (by omega)
      · cases h
      · cases h
      · cases h
      · cases h
      · exact key (by omega)
      · cases h
      · cases h
      · cases h
      · cases h
      · exact h
      · have := congrArg ZMod.val (Sum.inl.inj h)
        unfold inT at hz'
        omega
      · cases h
      · cases h
      · have := congrArg ZMod.val (Sum.inl.inj h)
        unfold inT at hz
        omega
      · have e1 := congrArg ZMod.val (Sum.inl.inj h)
        rw [hzv, hzv'] at e1
        have e2 := congrArg (fun t => phiN s (phiN s t)) e1
        simp only [(phi_facts _ hx).2.1, (phi_facts _ hy).2.1] at e2
        exact key (by omega)
    · exact absurd h (l5_mixed s hs h3 x c)
    · exact absurd h.symm (l5_mixed s hs h3 y b)
    · obtain ⟨w, hw, hwv⟩ := l5_apex s b
      obtain ⟨w', hw', hwv'⟩ := l5_apex s c
      rw [hw, hw'] at h
      have e := congrArg ZMod.val (Sum.inl.inj h)
      rw [hwv, hwv'] at e
      cases b <;> cases c <;> simp at e ⊢ <;> omega
  exact ⟨Equiv.ofBijective (rhoF s) (Finite.injective_iff_bijective.1 inj), fun v => rfl⟩

/-! ### Part 6 -/


lemma l6_tr_inl (s : ℕ) (a b : ZMod (12*s+8)) : tr s a (.inl b) = .inl (a + b) := rfl

lemma l6_tr_inr (s : ℕ) (a : ZMod (12*s+8)) (c : Bool) : tr s a (.inr c) = .inr c := rfl

lemma l6_tr_inv_inl (s : ℕ) (a b : ZMod (12*s+8)) : (tr s a)⁻¹ (.inl b) = .inl (b - a) := by
  rw [Perm.inv_eq_iff_eq, l6_tr_inl, add_sub_cancel]

lemma l6_tr_inv_inr (s : ℕ) (a : ZMod (12*s+8)) (c : Bool) : (tr s a)⁻¹ (.inr c) = .inr c := by
  rw [Perm.inv_eq_iff_eq, l6_tr_inr]

lemma l6_sig_inl (s : ℕ) (rho : Perm (V s)) (a b : ZMod (12*s+8)) :
    sig0 s rho (.inl a) (.inl b) = tr s a (rho (.inl (b - a))) := by
  simp only [sig0, Perm.mul_apply, l6_tr_inv_inl]

lemma l6_sig_inr (s : ℕ) (rho : Perm (V s)) (a : ZMod (12*s+8)) (c : Bool) :
    sig0 s rho (.inl a) (.inr c) = tr s a (rho (.inr c)) := by
  simp only [sig0, Perm.mul_apply, l6_tr_inv_inr]

lemma l6_val (s k : ℕ) (hk : k < 12*s+8) : ((k : ℕ) : ZMod (12*s+8)).val = k :=
  ZMod.val_natCast_of_lt hk

lemma l6_eq (s k : ℕ) (c : ZMod (12*s+8)) (h : c.val = k) : c = (k : ZMod (12*s+8)) := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  rw [← h, ZMod.natCast_zmod_val]

lemma l6_m (s : ℕ) : (12 : ZMod (12*s+8)) * s + 8 = 0 := by
  have h := ZMod.natCast_self (12*s+8)
  push_cast at h
  exact h

lemma l6_move (s : ℕ) (hs : 3 ≤ s)
    (phi_facts : ∀ x, inT s x → inT s (phiN s x) ∧ phiN s (phiN s (phiN s x)) = x ∧
      (x + phiN s x + phiN s (phiN s x)) % (12*s+8) = 0)
    (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (c : ZMod (12*s+8)) :
    rho (.inl c) ≠ .inl c ↔ (c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 12*s+7) := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  have hlt := ZMod.val_lt c
  rw [hrho]
  simp only [rhoF]
  split_ifs with h1 h2 h3
  · exact iff_of_true Sum.inr_ne_inl (by omega)
  · exact iff_of_true Sum.inr_ne_inl (by omega)
  · exact iff_of_false (fun h => h rfl) (by omega)
  · constructor
    · intro _; omega
    · intro _ h
      have h' := congrArg ZMod.val (Sum.inl.inj h)
      have hT : inT s (12*s+8 - c.val) := by unfold inT; omega
      obtain ⟨hq, -, hsum⟩ := phi_facts _ hT
      have hq' := hq
      unfold inT at hq'
      rw [l6_val s _ (by omega)] at h'
      have hr := (phi_facts _ hq).1
      unfold inT at hr
      have e : 12*s+8 - c.val + phiN s (12*s+8 - c.val) = 12*s+8 := by omega
      rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hsum
      omega

lemma l6_rho_T (s : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v)
    (p : ZMod (12*s+8)) (hp : inT s p.val) :
    rho (.inl (-p)) = .inl ((phiN s p.val : ℕ) : ZMod (12*s+8)) := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  unfold inT at hp
  have h0 : p ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at hp; omega
  have hv : (-p).val = 12*s+8 - p.val := by rw [ZMod.neg_val, if_neg h0]
  rw [hrho]
  simp only [rhoF, hv]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e : 12*s+8 - (12*s+8 - p.val) = p.val := by omega
  rw [e]

lemma l6_rho_A (s : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) :
    rho (.inl ((6*s+1 : ℕ) : ZMod (12*s+8))) = .inr false := by
  rw [hrho]
  simp only [rhoF, l6_val s (6*s+1) (by omega), if_true]

lemma l6_rho_B (s : ℕ) (hs : 3 ≤ s) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) :
    rho (.inl ((3 : ℕ) : ZMod (12*s+8))) = .inr true := by
  rw [hrho]
  simp only [rhoF, l6_val s 3 (by omega), if_true]
  rw [if_neg (by omega)]

lemma l6_pow (s : ℕ) (d : ZMod (12*s+8)) (k : ℕ) :
    (tr s d ^ k) (.inl 0) = .inl ((k : ZMod (12*s+8)) * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, l6_tr_inl]
    congr 1
    push_cast
    ring

lemma l6_tr_cycle (s d : ℕ) (hd : Nat.Coprime d (12*s+8)) :
    (tr s (d : ZMod (12*s+8))).IsCycle := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  haveI : Fact (1 < 12*s+8) := ⟨by omega⟩
  have hu : IsUnit (d : ZMod (12*s+8)) := (ZMod.isUnit_iff_coprime _ _).2 hd
  refine ⟨.inl 0, ?_, ?_⟩
  · rw [l6_tr_inl, add_zero]
    intro h
    exact hu.ne_zero (Sum.inl.inj h)
  · rintro (b | c) hy
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨((b * (↑u⁻¹ : ZMod (12*s+8))).val : ℤ), ?_⟩
      rw [zpow_natCast, l6_pow, ZMod.natCast_zmod_val, ← hu', Units.inv_mul_cancel_right]
    · exact absurd (l6_tr_inr s _ c) hy

lemma l6_apex_supp (s : ℕ) (d : ZMod (12*s+8)) (hd : d ≠ 0) (u : V s) (c : Bool) :
    tr s d u ≠ u ↔ G0 s (.inr c) u := by
  cases u with
  | inl b =>
    rw [l6_tr_inl]
    simp only [G0, ne_eq, iff_true, Sum.inl.injEq]
    intro h
    exact hd (by simpa using h)
  | inr e => simp [l6_tr_inr, G0]

theorem base_triRot (s : ℕ) (hs : 3 ≤ s)
    (phi_facts : ∀ x, inT s x → inT s (phiN s x) ∧ phiN s (phiN s (phiN s x)) = x ∧
      (x + phiN s x + phiN s (phiN s x)) % (12*s+8) = 0)
    (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (hc : rho.IsCycle) :
    TriRot (G0 s) (sig0 s rho) := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  haveI : Fact (1 < 12*s+8) := ⟨by omega⟩
  have cA : Nat.Coprime (6*s+1) (12*s+8) := by
    have e : 12*s+8 = 6 + 2*(6*s+1) := by omega
    rw [e, Nat.coprime_add_mul_right_right]
    have h2 : Nat.Coprime (6*s+1) 2 := by
      have e2 : 6*s+1 = 1 + (3*s)*2 := by omega
      rw [e2, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have h3 : Nat.Coprime (6*s+1) 3 := by
      have e3 : 6*s+1 = 1 + (2*s)*3 := by omega
      rw [e3, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    exact Nat.Coprime.mul_right h2 h3
  have cB : Nat.Coprime 3 (12*s+8) := by
    have e : 12*s+8 = 2 + (4*s+2)*3 := by omega
    rw [e, Nat.coprime_add_mul_right_right]
    norm_num
  have neA : ((6*s+1 : ℕ) : ZMod (12*s+8)) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).2 cA).ne_zero
  have neB : ((3 : ℕ) : ZMod (12*s+8)) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).2 cB).ne_zero
  have hm := l6_m s
  have hA : rho (.inr false) = .inl ((6*s+7 : ℕ) : ZMod (12*s+8)) := by rw [hrho]; rfl
  have hB : rho (.inr true) = .inl ((12*s+5 : ℕ) : ZMod (12*s+8)) := by rw [hrho]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | c)
    · exact hc.conj
    · cases c
      · exact l6_tr_cycle s _ cA
      · exact l6_tr_cycle s _ cB
  · rintro (a | c) u
    · cases u with
      | inl b =>
        have key : sig0 s rho (.inl a) (.inl b) ≠ .inl b ↔ rho (.inl (b - a)) ≠ .inl (b - a) := by
          rw [l6_sig_inl, not_iff_not]
          conv_lhs => rw [show (Sum.inl b : V s) = tr s a (.inl (b - a)) by rw [l6_tr_inl, add_sub_cancel]]
          exact (tr s a).injective.eq_iff
        rw [key, l6_move s hs phi_facts rho hrho]
        have h0 : (b - a).val = 0 ↔ b - a = 0 := ZMod.val_eq_zero _
        have h1 : (b - a).val = 1 ↔ b - a = 1 := by
          constructor
          · intro h; rw [l6_eq s 1 _ h, Nat.cast_one]
          · intro h; rw [h, ZMod.val_one]
        have h2 : (b - a).val = 12*s+7 ↔ b - a = -1 := by
          have e : ((12*s+7 : ℕ) : ZMod (12*s+8)) = -1 := by
            push_cast; linear_combination hm
          constructor
          · intro h; rw [l6_eq s _ _ h, e]
          · intro h; rw [h, ← e, l6_val s _ (by omega)]
        simp only [G0, ne_eq, h0, h1, h2]
      | inr c =>
        simp only [G0, iff_true]
        rw [l6_sig_inr]
        cases c
        · rw [hA, l6_tr_inl]; simp
        · rw [hB, l6_tr_inl]; simp
    · cases c
      · exact l6_apex_supp s _ neA u false
      · exact l6_apex_supp s _ neB u true
  · rintro (a | c) (b | e) h
    · have hab : sig0 s rho (.inl b) (.inl a) = tr s b (rho (.inl (a - b))) := l6_sig_inl _ _ _ _
      rw [hab]
      by_cases c1 : a - b = ((6*s+1 : ℕ) : ZMod (12*s+8))
      · rw [c1, l6_rho_A s rho hrho, l6_tr_inr]
        show tr s _ (.inl b) = .inl a
        rw [l6_tr_inl, ← c1, sub_add_cancel]
      by_cases c3 : a - b = ((3 : ℕ) : ZMod (12*s+8))
      · rw [c3, l6_rho_B s hs rho hrho, l6_tr_inr]
        show tr s _ (.inl b) = .inl a
        rw [l6_tr_inl, ← c3, sub_add_cancel]
      simp only [G0] at h
      obtain ⟨g0, g1, g2⟩ := h
      have hp : inT s (b - a).val := by
        have hlt := ZMod.val_lt (b - a)
        have n0 : (b - a).val ≠ 0 := fun h => g0 ((ZMod.val_eq_zero _).1 h)
        have n1 : (b - a).val ≠ 1 := fun h => g1 (by rw [l6_eq s 1 _ h, Nat.cast_one])
        have n2 : (b - a).val ≠ 12*s+7 := fun h => g2 (by
          rw [l6_eq s _ _ h]; push_cast; linear_combination hm)
        have n3 : (b - a).val ≠ 6*s+7 := fun h => c1 (by
          have := l6_eq s _ _ h
          push_cast at this ⊢
          linear_combination (-1 : ZMod (12*s+8)) * this - hm)
        have n4 : (b - a).val ≠ 12*s+5 := fun h => c3 (by
          have := l6_eq s _ _ h
          push_cast at this ⊢
          linear_combination (-1 : ZMod (12*s+8)) * this - hm)
        unfold inT; omega
      have r1 := l6_rho_T s rho hrho (b - a) hp
      rw [neg_sub] at r1
      rw [r1, l6_tr_inl]
      obtain ⟨hq, -, hsum⟩ := phi_facts _ hp
      have hq' := hq
      unfold inT at hq'
      have hqv := l6_val s (phiN s (b - a).val) (by omega)
      have r2 := l6_rho_T s rho hrho ((phiN s (b - a).val : ℕ) : ZMod (12*s+8)) (by rw [hqv]; exact hq)
      rw [hqv] at r2
      rw [l6_sig_inl, sub_add_cancel_left, r2, l6_tr_inl]
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hsum)
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val] at hz
      congr 1
      linear_combination hz
    · cases e
      · have hw : sig0 s rho (.inr false) (.inl a) = .inl (((6*s+1 : ℕ) : ZMod (12*s+8)) + a) := rfl
        rw [hw, l6_sig_inr, hA, l6_tr_inl]
        congr 1
        push_cast
        linear_combination hm
      · have hw : sig0 s rho (.inr true) (.inl a) = .inl (((3 : ℕ) : ZMod (12*s+8)) + a) := rfl
        rw [hw, l6_sig_inr, hB, l6_tr_inl]
        congr 1
        push_cast
        linear_combination hm
    · cases c
      · rw [l6_sig_inr, hA, l6_tr_inl, l6_sig_inl]
        have e1 : b - (b + ((6*s+7 : ℕ) : ZMod (12*s+8))) = ((6*s+1 : ℕ) : ZMod (12*s+8)) := by
          push_cast; linear_combination (-1 : ZMod (12*s+8)) * hm
        rw [e1, l6_rho_A s rho hrho, l6_tr_inr]
      · rw [l6_sig_inr, hB, l6_tr_inl, l6_sig_inl]
        have e1 : b - (b + ((12*s+5 : ℕ) : ZMod (12*s+8))) = ((3 : ℕ) : ZMod (12*s+8)) := by
          push_cast; linear_combination (-1 : ZMod (12*s+8)) * hm
        rw [e1, l6_rho_B s hs rho hrho, l6_tr_inr]
    · exact h.elim

/-! ### Part 7 -/


lemma l7_add (s a b c : ℕ) (h : a + b = c ∨ a + b = c + (12*s+8)) :
    ((a : ℕ) : ZMod (12*s+8)) + ((b : ℕ) : ZMod (12*s+8)) = ((c : ℕ) : ZMod (12*s+8)) := by
  rw [← Nat.cast_add]
  rcases h with h | h
  · rw [h]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma l7_cne (s a b : ℕ) (ha : a < 12*s+8) (hb : b < 12*s+8) (h : a ≠ b) :
    ((a : ℕ) : ZMod (12*s+8)) ≠ ((b : ℕ) : ZMod (12*s+8)) := by
  intro e
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact h e

lemma l7_ne (s a b : ℕ) (ha : a < 12*s+8) (hb : b < 12*s+8) (h : a ≠ b) : pt s a ≠ pt s b :=
  fun e => l7_cne s a b ha hb h (Sum.inl.inj e)

lemma l7_tr (s a b c : ℕ) (h : a + b = c ∨ a + b = c + (12*s+8)) :
    tr s ((a : ℕ) : ZMod (12*s+8)) (pt s b) = pt s c :=
  congrArg Sum.inl (l7_add s a b c h)

lemma l7_base (s : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (a b d r c : ℕ)
    (hd : a + d = b ∨ a + d = b + (12*s+8)) (hr : rhoF s (pt s d) = pt s r)
    (hc : a + r = c ∨ a + r = c + (12*s+8)) :
    sig0 s rho (pt s a) (pt s b) = pt s c := by
  have h1 : (tr s ((a : ℕ) : ZMod (12*s+8)))⁻¹ (pt s b) = pt s d := by
    rw [Perm.inv_eq_iff_eq]; exact (l7_tr s a d b hd).symm
  show tr s ((a : ℕ) : ZMod (12*s+8)) (rho ((tr s ((a : ℕ) : ZMod (12*s+8)))⁻¹ (pt s b))) = pt s c
  rw [h1, hrho, hr, l7_tr s a r c hc]

lemma l7_apex (s : ℕ) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v) (a : ℕ) (e : Bool) (k c : ℕ)
    (hr : rhoF s (.inr e) = pt s k) (hc : a + k = c ∨ a + k = c + (12*s+8)) :
    sig0 s rho (pt s a) (.inr e) = pt s c := by
  have h1 : (tr s ((a : ℕ) : ZMod (12*s+8)))⁻¹ (.inr e) = .inr e := by
    rw [Perm.inv_eq_iff_eq]; rfl
  show tr s ((a : ℕ) : ZMod (12*s+8)) (rho ((tr s ((a : ℕ) : ZMod (12*s+8)))⁻¹ (.inr e))) = pt s c
  rw [h1, hrho, hr, l7_tr s a k c hc]

lemma l7_rho (s d r : ℕ) (hd : d < 12*s+8) (h1 : d ≠ 6*s+1) (h3 : d ≠ 3) (h0 : d ≠ 0) (h01 : d ≠ 1)
    (h7 : d ≠ 12*s+7) (hr : phiN s (12*s+8 - d) = r) : rhoF s (pt s d) = pt s r := by
  have hv : ((d : ℕ) : ZMod (12*s+8)).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  simp only [rhoF, pt, hv]
  rw [if_neg h1, if_neg h3, if_neg (by omega), hr]

lemma l7_phi1 (s : ℕ) : phiN s 6 = 9*s+4 := by
  unfold phiN; rw [if_pos rfl]

lemma l7_phi2 (s : ℕ) (hs : 3 ≤ s) : phiN s (12*s+2) = 9*s+9 := by
  unfold phiN; iterate 3 rw [if_neg (by omega)]
  rw [if_pos rfl]

lemma l7_phi3 (s : ℕ) (hs : 3 ≤ s) : phiN s (3*s+4) = 6*s+2 := by
  unfold phiN; iterate 13 rw [if_neg (by omega)]
  rw [if_pos rfl]

lemma l7_phi4 (s : ℕ) (hs : 3 ≤ s) : phiN s (3*s-1) = 3*s+1 := by
  unfold phiN; iterate 9 rw [if_neg (by omega)]
  rw [if_pos rfl]

lemma l7_phi5 (s : ℕ) (hs : 3 ≤ s) : phiN s 3 = 6*s := by
  unfold phiN; iterate 6 rw [if_neg (by omega)]
  rw [if_pos rfl]

lemma l7_G0 (s a b d : ℕ) (h : a + d = b ∨ a + d = b + (12*s+8)) (hd : d < 12*s+8)
    (h0 : d ≠ 0) (h1 : d ≠ 1) (h7 : d ≠ 12*s+7) : G0 s (pt s a) (pt s b) := by
  have e : ((b : ℕ) : ZMod (12*s+8)) - (a : ℕ) = (d : ℕ) := by
    rw [← l7_add s a d b h]; ring
  have m1 : ((12*s+7 : ℕ) : ZMod (12*s+8)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.natCast_self _
  show _ ∧ _ ∧ _
  rw [e, ← m1, ← Nat.cast_zero, ← Nat.cast_one]
  exact ⟨l7_cne s d 0 hd (by omega) h0, l7_cne s d 1 hd (by omega) h1, l7_cne s d _ hd (by omega) h7⟩

lemma l7_nG0 (s a b : ℕ) (h : a + 1 = b) : ¬ G0 s (pt s a) (pt s b) := by
  intro g
  refine g.2.1 ?_
  subst h
  rw [Nat.cast_add, Nat.cast_one]; ring

lemma l7_G0s (s : ℕ) : ∀ a b, G0 s a b → G0 s b a := by
  rintro (a | a) (b | b) h
  · obtain ⟨h0, h1, h2⟩ := h
    refine ⟨fun e => h0 ?_, fun e => h2 ?_, fun e => h1 ?_⟩
    · rw [← neg_sub, e, neg_zero]
    · rw [← neg_sub, e]
    · rw [← neg_sub, e, neg_neg]
  all_goals exact h

lemma l7_G0i (s : ℕ) : ∀ a, ¬ G0 s a a := by
  rintro (a | a) h
  · exact h.1 (sub_self a)
  · exact h

lemma l7_fs {V : Type} {G : V → V → Prop} (x y u w : V) (h : ∀ a b, G a b → G b a) :
    ∀ a b, flipG G x y u w a b → flipG G x y u w b a := by
  rintro a b (⟨g, n1, n2⟩ | ⟨p, q⟩ | ⟨p, q⟩)
  · exact Or.inl ⟨h a b g, fun c => n2 ⟨c.2, c.1⟩, fun c => n1 ⟨c.2, c.1⟩⟩
  · exact Or.inr (Or.inr ⟨q, p⟩)
  · exact Or.inr (Or.inl ⟨q, p⟩)

lemma l7_fi {V : Type} {G : V → V → Prop} (x y u w : V) (h : ∀ a, ¬ G a a) (huw : u ≠ w) :
    ∀ a, ¬ flipG G x y u w a a := by
  rintro a (⟨g, _⟩ | ⟨p, q⟩ | ⟨p, q⟩)
  · exact h a g
  · exact huw (p.symm.trans q)
  · exact huw (q.symm.trans p)

lemma l7_R {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w v : V)
    (h1 : v ≠ x) (h2 : v ≠ y) (h3 : v ≠ u) (h4 : v ≠ w) : flipR σ x y u w v = σ v := by
  simp [flipR, h1, h2, h3, h4]

lemma l7_Ru {V : Type} [DecidableEq V] (σ : V → Perm V) (x y u w : V)
    (h1 : u ≠ x) (h2 : u ≠ y) : flipR σ x y u w u = swap w x * σ u := by
  simp [flipR, h1, h2]

theorem patched (s : ℕ) (hs : 3 ≤ s) (rho : Perm (V s)) (hrho : ∀ v, rho v = rhoF s v)
    (h : TriRot (G0 s) (sig0 s rho))
    (flip_triRot : ∀ {G : V s → V s → Prop} {σ : V s → Perm (V s)}, TriRot G σ →
      (∀ a b, G a b → G b a) → (∀ a, ¬ G a a) → ∀ {x y u w : V s}, G x y → σ y x = u → σ x y = w →
      u ≠ w → ¬ G u w → σ x w ≠ y → σ y u ≠ x → TriRot (flipG G x y u w) (flipR σ x y u w)) :
    ∃ σ, TriRot (G4 s) σ := by
  have nx : ∀ a b, a < 12*s+8 → b < 12*s+8 → a ≠ b → pt s a ≠ pt s b := l7_ne s
  have nA : ∀ a (e : Bool), pt s a ≠ .inr e := fun a e => Sum.inl_ne_inr
  have nA' : ∀ a (e : Bool), (.inr e : V s) ≠ pt s a := fun a e => Sum.inr_ne_inl
  have nAB : (.inr false : V s) ≠ .inr true := by simp
  have rA : rhoF s (.inr false) = pt s (6*s+7) := rfl
  have rB : rhoF s (.inr true) = pt s (12*s+5) := rfl
  -- base values
  have r6 : rhoF s (pt s 6) = pt s (9*s+9) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - 6 = 12*s+2 by omega, l7_phi2 s hs]
  have r122 : rhoF s (pt s (12*s+2)) = pt s (9*s+4) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - (12*s+2) = 6 by omega, l7_phi1 s]
  have r94 : rhoF s (pt s (9*s+4)) = pt s (6*s+2) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - (9*s+4) = 3*s+4 by omega, l7_phi3 s hs]
  have r99 : rhoF s (pt s (9*s+9)) = pt s (3*s+1) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - (9*s+9) = 3*s-1 by omega, l7_phi4 s hs]
  have r125 : rhoF s (pt s (12*s+5)) = pt s (6*s) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - (12*s+5) = 3 by omega, l7_phi5 s hs]
  have r67 : rhoF s (pt s (6*s+7)) = pt s (phiN s (6*s+1)) := by
    refine l7_rho s _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [show 12*s+8 - (6*s+7) = 6*s+1 by omega]
  have B := fun a b d r c => l7_base s rho hrho a b d r c
  have v1 : sig0 s rho (pt s (12*s+2)) (pt s 0) = pt s (9*s+3) :=
    B _ _ 6 _ _ (by omega) r6 (by omega)
  have v2 : sig0 s rho (pt s 0) (pt s (12*s+2)) = pt s (9*s+4) :=
    B _ _ (12*s+2) _ _ (by omega) r122 (by omega)
  have v3 : sig0 s rho (pt s 0) (pt s (9*s+4)) = pt s (6*s+2) :=
    B _ _ (9*s+4) _ _ (by omega) r94 (by omega)
  have v4 : sig0 s rho (pt s (12*s+2)) (pt s (9*s+3)) = pt s (3*s-5) :=
    B _ _ (9*s+9) _ _ (by omega) r99 (by omega)
  have v5 : sig0 s rho (pt s (6*s+1)) (.inr false) = pt s 0 :=
    l7_apex s rho hrho _ _ _ _ rA (by omega)
  have v6 : sig0 s rho (.inr false) (pt s (6*s+1)) = pt s (12*s+2) := l7_tr s _ _ _ (by omega)
  have v7 : sig0 s rho (.inr false) (pt s (12*s+2)) = pt s (6*s-5) := l7_tr s _ _ _ (by omega)
  have v8 : sig0 s rho (pt s (6*s+1)) (pt s 0) ≠ .inr false := by
    rw [B (6*s+1) 0 (6*s+7) (phiN s (6*s+1)) ((6*s+1 + phiN s (6*s+1)) % (12*s+8)) (by omega) r67 ?_]
    · exact nA _ _
    · have hp : phiN s (6*s+1) < 12*s+8 := by
        unfold phiN; iterate 26 rw [if_neg (by omega)]
        rw [if_pos (by omega)]; omega
      rcases lt_or_ge (6*s+1 + phiN s (6*s+1)) (12*s+8) with h | h
      · left; rw [Nat.mod_eq_of_lt h]
      · right; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  have v9 : sig0 s rho (pt s (9*s)) (pt s (9*s+6)) = pt s (6*s+1) :=
    B _ _ 6 _ _ (by omega) r6 (by omega)
  have v10 : sig0 s rho (pt s (9*s+6)) (pt s (9*s)) = pt s (6*s+2) :=
    B _ _ (12*s+2) _ _ (by omega) r122 (by omega)
  have v11 : sig0 s rho (pt s (9*s+6)) (pt s (6*s+2)) = pt s (3*s) :=
    B _ _ (9*s+4) _ _ (by omega) r94 (by omega)
  have v12 : sig0 s rho (pt s (9*s)) (pt s (6*s+1)) = pt s (12*s+1) :=
    B _ _ (9*s+9) _ _ (by omega) r99 (by omega)
  have v13 : sig0 s rho (pt s (9*s+3)) (.inr true) = pt s (9*s) :=
    l7_apex s rho hrho _ _ _ _ rB (by omega)
  have v14 : sig0 s rho (.inr true) (pt s (9*s+3)) = pt s (9*s+6) := l7_tr s _ _ _ (by omega)
  have v15 : sig0 s rho (.inr true) (pt s (9*s+6)) = pt s (9*s+9) := l7_tr s _ _ _ (by omega)
  have v16 : sig0 s rho (pt s (9*s+3)) (pt s (9*s)) = pt s (3*s-5) :=
    B _ _ (12*s+5) _ _ (by omega) r125 (by omega)
  -- flip 1
  have n1 : pt s (9*s+3) ≠ pt s (9*s+4) := nx _ _ (by omega) (by omega) (by omega)
  have s1 := l7_fs (pt s 0) (pt s (12*s+2)) (pt s (9*s+3)) (pt s (9*s+4)) (l7_G0s s)
  have i1 := l7_fi (pt s 0) (pt s (12*s+2)) (pt s (9*s+3)) (pt s (9*s+4)) (l7_G0i s) n1
  have t1 := flip_triRot h (l7_G0s s) (l7_G0i s)
    (x := pt s 0) (y := pt s (12*s+2)) (u := pt s (9*s+3)) (w := pt s (9*s+4))
    (l7_G0 s 0 (12*s+2) (12*s+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    v1 v2 n1 (l7_nG0 s _ _ (by omega))
    (by rw [v3]; exact nx _ _ (by omega) (by omega) (by omega))
    (by rw [v4]; exact nx _ _ (by omega) (by omega) (by omega))
  -- flip 2
  set σ1 := flipR (sig0 s rho) (pt s 0) (pt s (12*s+2)) (pt s (9*s+3)) (pt s (9*s+4)) with hσ1
  have e1A : ∀ e : Bool, σ1 (.inr e) = sig0 s rho (.inr e) := fun e =>
    l7_R _ _ _ _ _ _ (nA' _ _) (nA' _ _) (nA' _ _) (nA' _ _)
  have e1 : ∀ a, a < 12*s+8 → a ≠ 0 → a ≠ 12*s+2 → a ≠ 9*s+3 → a ≠ 9*s+4 →
      σ1 (pt s a) = sig0 s rho (pt s a) := fun a ha h1 h2 h3 h4 =>
    l7_R _ _ _ _ _ _ (nx _ _ ha (by omega) h1) (nx _ _ ha (by omega) h2)
      (nx _ _ ha (by omega) h3) (nx _ _ ha (by omega) h4)
  have e161 : σ1 (pt s (6*s+1)) = sig0 s rho (pt s (6*s+1)) :=
    e1 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have n2 : pt s 0 ≠ pt s (12*s+2) := nx _ _ (by omega) (by omega) (by omega)
  have s2 := l7_fs (.inr false) (pt s (6*s+1)) (pt s 0) (pt s (12*s+2)) s1
  have i2 := l7_fi (.inr false) (pt s (6*s+1)) (pt s 0) (pt s (12*s+2)) i1 n2
  have t2 := flip_triRot t1 s1 i1
    (x := .inr false) (y := pt s (6*s+1)) (u := pt s 0) (w := pt s (12*s+2))
    (Or.inl ⟨trivial, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩)
    (by rw [e161, v5]) (by rw [e1A, v6]) n2
    (by
      rintro (⟨_, c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩)
      · exact c ⟨rfl, rfl⟩
      · exact nx 0 (9*s+3) (by omega) (by omega) (by omega) c
      · exact nx 0 (9*s+4) (by omega) (by omega) (by omega) c)
    (by rw [e1A, v7]; exact nx _ _ (by omega) (by omega) (by omega))
    (by rw [e161]; exact v8)
  -- flip 3
  set σ2 := flipR σ1 (.inr false) (pt s (6*s+1)) (pt s 0) (pt s (12*s+2)) with hσ2
  have e2 : ∀ a, a < 12*s+8 → a ≠ 6*s+1 → a ≠ 0 → a ≠ 12*s+2 → σ2 (pt s a) = σ1 (pt s a) :=
    fun a ha h1 h2 h3 => l7_R _ _ _ _ _ _ (nA _ _) (nx _ _ ha (by omega) h1)
      (nx _ _ ha (by omega) h2) (nx _ _ ha (by omega) h3)
  have e296 : σ2 (pt s (9*s+6)) = sig0 s rho (pt s (9*s+6)) := by
    rw [e2 _ (by omega) (by omega) (by omega) (by omega),
      e1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have e29 : σ2 (pt s (9*s)) = sig0 s rho (pt s (9*s)) := by
    rw [e2 _ (by omega) (by omega) (by omega) (by omega),
      e1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have n3 : pt s (6*s+1) ≠ pt s (6*s+2) := nx _ _ (by omega) (by omega) (by omega)
  have s3 := l7_fs (pt s (9*s+6)) (pt s (9*s)) (pt s (6*s+1)) (pt s (6*s+2)) s2
  have i3 := l7_fi (pt s (9*s+6)) (pt s (9*s)) (pt s (6*s+1)) (pt s (6*s+2)) i2 n3
  have g3 : G2 s (pt s (9*s+6)) (pt s (9*s)) := by
    refine Or.inl ⟨Or.inl ⟨l7_G0 s (9*s+6) (9*s) (12*s+2) (by omega) (by omega) (by omega)
      (by omega) (by omega), ?_, ?_⟩, fun c => nA _ _ c.1, ?_⟩
    · exact fun c => nx (9*s+6) 0 (by omega) (by omega) (by omega) c.1
    · exact fun c => nx (9*s+6) (12*s+2) (by omega) (by omega) (by omega) c.1
    · exact fun c => nx (9*s+6) (6*s+1) (by omega) (by omega) (by omega) c.1
  have m3 : ¬ G2 s (pt s (6*s+1)) (pt s (6*s+2)) := by
    rintro (⟨(⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩), _⟩ | ⟨c, _⟩ | ⟨c, _⟩)
    · exact l7_nG0 s (6*s+1) (6*s+2) (by omega) c
    · exact nx (6*s+1) (9*s+3) (by omega) (by omega) (by omega) c
    · exact nx (6*s+1) (9*s+4) (by omega) (by omega) (by omega) c
    · exact nx (6*s+1) 0 (by omega) (by omega) (by omega) c
    · exact nx (6*s+1) (12*s+2) (by omega) (by omega) (by omega) c
  have t3 := flip_triRot t2 s2 i2
    (x := pt s (9*s+6)) (y := pt s (9*s)) (u := pt s (6*s+1)) (w := pt s (6*s+2))
    g3 (by rw [e29, v9]) (by rw [e296, v10]) n3 m3
    (by rw [e296, v11]; exact nx _ _ (by omega) (by omega) (by omega))
    (by rw [e29, v12]; exact nx _ _ (by omega) (by omega) (by omega))
  -- flip 4
  set σ3 := flipR σ2 (pt s (9*s+6)) (pt s (9*s)) (pt s (6*s+1)) (pt s (6*s+2)) with hσ3
  have e3B : σ3 (.inr true) = sig0 s rho (.inr true) := by
    have a : σ3 (.inr true) = σ2 (.inr true) :=
      l7_R _ _ _ _ _ _ (nA' _ _) (nA' _ _) (nA' _ _) (nA' _ _)
    have b : σ2 (.inr true) = σ1 (.inr true) :=
      l7_R _ _ _ _ _ _ nAB.symm (nA' _ _) (nA' _ _) (nA' _ _)
    rw [a, b, e1A]
  have e393 : σ3 (pt s (9*s+3)) = swap (pt s (9*s+4)) (pt s 0) * sig0 s rho (pt s (9*s+3)) := by
    have a : σ3 (pt s (9*s+3)) = σ2 (pt s (9*s+3)) :=
      l7_R _ _ _ _ _ _ (nx _ _ (by omega) (by omega) (by omega))
        (nx _ _ (by omega) (by omega) (by omega)) (nx _ _ (by omega) (by omega) (by omega))
        (nx _ _ (by omega) (by omega) (by omega))
    have b : σ1 (pt s (9*s+3)) = swap (pt s (9*s+4)) (pt s 0) * sig0 s rho (pt s (9*s+3)) :=
      l7_Ru _ _ _ _ _ (nx _ _ (by omega) (by omega) (by omega))
        (nx _ _ (by omega) (by omega) (by omega))
    rw [a, e2 _ (by omega) (by omega) (by omega) (by omega), b]
  have n4 : pt s (9*s) ≠ pt s (9*s+6) := nx _ _ (by omega) (by omega) (by omega)
  have g4 : G3 s (.inr true) (pt s (9*s+3)) :=
    Or.inl ⟨Or.inl ⟨Or.inl ⟨trivial, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩,
      fun c => nAB.symm c.1, fun c => nA' _ _ c.1⟩, fun c => nA' _ _ c.1, fun c => nA' _ _ c.1⟩
  have m4 : ¬ G3 s (pt s (9*s)) (pt s (9*s+6)) := by
    rintro (⟨_, _, c⟩ | ⟨c, _⟩ | ⟨c, _⟩)
    · exact c ⟨rfl, rfl⟩
    · exact nx (9*s) (6*s+1) (by omega) (by omega) (by omega) c
    · exact nx (9*s) (6*s+2) (by omega) (by omega) (by omega) c
  have sw : swap (pt s (9*s+4)) (pt s 0) (pt s (9*s)) = pt s (9*s) :=
    swap_apply_of_ne_of_ne (nx _ _ (by omega) (by omega) (by omega))
      (nx _ _ (by omega) (by omega) (by omega))
  have sw' : swap (pt s (9*s+4)) (pt s 0) (pt s (3*s-5)) = pt s (3*s-5) :=
    swap_apply_of_ne_of_ne (nx _ _ (by omega) (by omega) (by omega))
      (nx _ _ (by omega) (by omega) (by omega))
  have t4 := flip_triRot t3 s3 i3
    (x := .inr true) (y := pt s (9*s+3)) (u := pt s (9*s)) (w := pt s (9*s+6))
    g4 (by rw [e393, Perm.mul_apply, v13, sw]) (by rw [e3B, v14]) n4 m4
    (by rw [e3B, v15]; exact nx _ _ (by omega) (by omega) (by omega))
    (by rw [e393, Perm.mul_apply, v16, sw']; exact nA _ _)
  exact ⟨_, t4⟩

/-! ### Part 8 -/


theorem l8_transfer {V W : Type} (e : W ≃ V) (G : V → V → Prop) (H : W → W → Prop)
    (hH : ∀ i j, H i j ↔ G (e i) (e j)) (σ : V → Perm V) (h : TriRot G σ) :
    TriRot H (fun i => e.symm.permCongrHom (σ (e i))) := by
  have key : ∀ (p : Perm V) (x : W), e.symm.permCongrHom p x = e.symm (p (e x)) := fun p x => rfl
  have ne : ∀ (p : Perm V) (x : W), e.symm.permCongrHom p x ≠ x ↔ p (e x) ≠ e x := by
    intro p x
    rw [key, Ne, Ne, e.symm_apply_eq]
  constructor
  · intro v
    obtain ⟨x, hx, hc⟩ := h.cyc (e v)
    refine ⟨e.symm x, ?_, ?_⟩
    · rw [ne, e.apply_symm_apply]; exact hx
    · intro y hy
      rw [ne] at hy
      obtain ⟨k, hk⟩ := hc hy
      refine ⟨k, ?_⟩
      rw [← map_zpow, key, e.apply_symm_apply, hk, e.symm_apply_apply]
  · intro v u
    rw [ne, hH]
    exact h.supp _ _
  · intro u v huv
    simp only [key, e.apply_symm_apply]
    rw [h.tri _ _ ((hH _ _).1 huv), e.symm_apply_apply]

theorem l8_pt_inj (s a b : ℕ) (ha : a < 12*s+8) (hb : b < 12*s+8) : pt s a = pt s b ↔ a = b := by
  unfold pt
  rw [Sum.inl.injEq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem l8_G0 (s a b : ℕ) (ha : a < 12*s+8) (hb : b < 12*s+8) :
    G0 s (pt s a) (pt s b) ↔ a ≠ b ∧ ¬ (a+1 = b ∨ (a = 12*s+7 ∧ b = 0)) ∧ ¬ (b+1 = a ∨ (b = 12*s+7 ∧ a = 0)) := by
  have step : ∀ a b : ℕ, a < 12*s+8 → b < 12*s+8 →
      ((b : ZMod (12*s+8)) - (a : ZMod (12*s+8)) = 1 ↔ (a+1 = b ∨ (a = 12*s+7 ∧ b = 0))) := by
    intro a b ha hb
    rw [sub_eq_iff_eq_add', ← Nat.cast_one (R := ZMod (12*s+8)), ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
    rcases (show a + 1 < 12*s+8 ∨ a + 1 = 12*s+8 by omega) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [h, Nat.mod_self]; omega
  have h0 : (b : ZMod (12*s+8)) - (a : ZMod (12*s+8)) = 0 ↔ a = b := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact eq_comm
  have h2 : (b : ZMod (12*s+8)) - (a : ZMod (12*s+8)) = -1 ↔ (b+1 = a ∨ (b = 12*s+7 ∧ a = 0)) := by
    rw [← step b a hb ha, ← neg_sub, neg_inj]
  unfold pt G0
  simp only [Ne, h0, h2, step a b ha hb]

theorem l8_taut (B R1 R1' F1 F1' R3 R3' F3 F3' : Prop) (h1 : R1 → B) (h1' : R1' → B) (h3 : R3 → B) (h3' : R3' → B)
    (d : F3 → ¬ R3 ∧ ¬ R3') (d' : F3' → ¬ R3 ∧ ¬ R3') (e : F1 → ¬ R3 ∧ ¬ R3') (e' : F1' → ¬ R3 ∧ ¬ R3') :
    (((((B ∧ ¬ R1 ∧ ¬ R1') ∨ F1 ∨ F1') ∨ R1 ∨ R1') ∧ ¬ R3 ∧ ¬ R3') ∨ F3 ∨ F3') ∨ R3' ∨ R3 ↔
      B ∨ F1 ∨ F1' ∨ F3 ∨ F3' := by
  by_cases r1 : R1 <;> by_cases r1' : R1' <;> by_cases r3 : R3 <;> by_cases r3' : R3' <;> simp_all [or_assoc]

theorem l8_pp (s a b : ℕ) (hs : 3 ≤ s) (ha : a < 12*s+8) (hb : b < 12*s+8) :
    G4 s (pt s a) (pt s b) ↔ a ≠ b ∧ (¬ (a+1 = b ∨ b+1 = a ∨ (a = 12*s+7 ∧ b = 0) ∨ (b = 12*s+7 ∧ a = 0))
      ∨ (a = 9*s+3 ∧ b = 9*s+4) ∨ (a = 9*s+4 ∧ b = 9*s+3) ∨ (a = 6*s+1 ∧ b = 6*s+2) ∨ (a = 6*s+2 ∧ b = 6*s+1)) := by
  have hA : ∀ k, pt s k ≠ .inr false := fun k => by simp [pt]
  have hB : ∀ k, pt s k ≠ .inr true := fun k => by simp [pt]
  have key : G4 s (pt s a) (pt s b) ↔ G0 s (pt s a) (pt s b) ∨ (a = 9*s+3 ∧ b = 9*s+4) ∨ (a = 9*s+4 ∧ b = 9*s+3)
      ∨ (a = 6*s+1 ∧ b = 6*s+2) ∨ (a = 6*s+2 ∧ b = 6*s+1) := by
    have g1 : a = 0 ∧ b = 12*s+2 → G0 s (pt s a) (pt s b) := fun h => (l8_G0 s a b ha hb).2 (by omega)
    have g2 : a = 12*s+2 ∧ b = 0 → G0 s (pt s a) (pt s b) := fun h => (l8_G0 s a b ha hb).2 (by omega)
    have g3 : a = 9*s+6 ∧ b = 9*s → G0 s (pt s a) (pt s b) := fun h => (l8_G0 s a b ha hb).2 (by omega)
    have g4 : a = 9*s ∧ b = 9*s+6 → G0 s (pt s a) (pt s b) := fun h => (l8_G0 s a b ha hb).2 (by omega)
    unfold G4 G3 G2 G1 flipG
    simp (disch := omega) only [l8_pt_inj, hA, hB, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or]
    exact l8_taut _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 (by omega) (by omega) (by omega) (by omega)
  rw [key, l8_G0 s a b ha hb]
  constructor
  · rintro (⟨h, h1, h2⟩ | h | h | h | h)
    · refine ⟨h, Or.inl ?_⟩
      rintro (c | c | c | c)
      · exact h1 (Or.inl c)
      · exact h2 (Or.inl c)
      · exact h1 (Or.inr c)
      · exact h2 (Or.inr c)
    all_goals exact ⟨by omega, by omega⟩
  · rintro ⟨h, hc | hc⟩
    · exact Or.inl ⟨h, fun c => hc (by omega), fun c => hc (by omega)⟩
    · exact Or.inr hc

theorem l8_Ap (s a : ℕ) (hs : 3 ≤ s) (ha : a < 12*s+8) :
    (G4 s (.inr false) (pt s a) ↔ a ≠ 6*s+1) ∧ (G4 s (pt s a) (.inr false) ↔ a ≠ 6*s+1) := by
  have hA : ∀ k, pt s k ≠ .inr false := fun k => by simp [pt]
  have hA' : ∀ k, (.inr false : V s) ≠ pt s k := fun k => by simp [pt]
  have hB : ∀ k, pt s k ≠ .inr true := fun k => by simp [pt]
  have g : G0 s (.inr false) (pt s a) ∧ G0 s (pt s a) (.inr false) := ⟨trivial, trivial⟩
  have hAB : (.inr false : V s) ≠ .inr true := by simp
  unfold G4 G3 G2 G1 flipG
  simp (disch := omega) only [g, l8_pt_inj, hA, hA', hB, hAB, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or, and_self, not_true_eq_false]

theorem l8_Bp (s a : ℕ) (hs : 3 ≤ s) (ha : a < 12*s+8) :
    (G4 s (.inr true) (pt s a) ↔ a ≠ 9*s+3) ∧ (G4 s (pt s a) (.inr true) ↔ a ≠ 9*s+3) := by
  have hA : ∀ k, pt s k ≠ .inr false := fun k => by simp [pt]
  have hB : ∀ k, pt s k ≠ .inr true := fun k => by simp [pt]
  have hB' : ∀ k, (.inr true : V s) ≠ pt s k := fun k => by simp [pt]
  have g : G0 s (.inr true) (pt s a) ∧ G0 s (pt s a) (.inr true) := ⟨trivial, trivial⟩
  have hAB : (.inr true : V s) ≠ .inr false := by simp
  unfold G4 G3 G2 G1 flipG
  simp (disch := omega) only [g, l8_pt_inj, hA, hB', hB, hAB, false_and, and_false, not_false_eq_true, and_true, true_and, or_false, false_or, and_self, not_true_eq_false]

theorem l8_AB (s : ℕ) (x y : Bool) : ¬ G4 s (.inr x) (.inr y) := by
  have h : ∀ k (z : Bool), (.inr z : V s) ≠ pt s k := fun k z => by simp [pt]
  have g : ¬ G0 s (.inr x) (.inr y) := fun h => h
  unfold G4 G3 G2 G1 flipG
  simp only [g, h, false_and, and_false, or_false, not_false_eq_true]

private def l8_f (s i : ℕ) : V s :=
  if i ≤ 3*s+1 then pt s (6*s+2+i) else if i = 3*s+2 then .inr true else if i = 3*s+3 then .inr false
  else if i ≤ 9*s+5 then pt s (9*s+5-i) else pt s (21*s+13-i)

theorem l8_cases (s i : ℕ) (hi : i < 12*s+10) :
    (∃ a, a < 12*s+8 ∧ l8_f s i = pt s a ∧ ((i ≤ 3*s+1 ∧ a = 6*s+2+i) ∨ (3*s+4 ≤ i ∧ i ≤ 9*s+5 ∧ a + i = 9*s+5)
      ∨ (9*s+6 ≤ i ∧ a + i = 21*s+13)))
    ∨ (i = 3*s+2 ∧ l8_f s i = .inr true) ∨ (i = 3*s+3 ∧ l8_f s i = .inr false) := by
  unfold l8_f
  split_ifs with h1 h2 h3 h4
  · exact .inl ⟨_, by omega, rfl, by omega⟩
  · exact .inr (.inl ⟨h2, rfl⟩)
  · exact .inr (.inr ⟨h3, rfl⟩)
  · exact .inl ⟨_, by omega, rfl, by omega⟩
  · exact .inl ⟨_, by omega, rfl, by omega⟩

theorem l8_adj (s : ℕ) (hs : 3 ≤ s) (i j : Fin (12*s+10)) :
    adj (12*s+10) i j ↔ G4 s (l8_f s i.val) (l8_f s j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold adj
  rw [Ne, Fin.ext_iff]
  rcases l8_cases s i.val hi with ⟨a, ha, ei, ca⟩ | ⟨ci, ei⟩ | ⟨ci, ei⟩ <;>
  rcases l8_cases s j.val hj with ⟨b, hb, ej, cb⟩ | ⟨cj, ej⟩ | ⟨cj, ej⟩ <;>
  rw [ei, ej]
  · rw [l8_pp s a b hs ha hb]
    rcases ca with ca | ca | ca <;> rcases cb with cb | cb | cb <;> omega
  · rw [(l8_Bp s a hs ha).2]; omega
  · rw [(l8_Ap s a hs ha).2]; omega
  · rw [(l8_Bp s b hs hb).1]; omega
  · simp only [l8_AB, iff_false]; omega
  · simp only [l8_AB, iff_false]; omega
  · rw [(l8_Ap s b hs hb).1]; omega
  · simp only [l8_AB, iff_false]; omega
  · simp only [l8_AB, iff_false]; omega

theorem l8_inj (s : ℕ) (i j : ℕ) (hi : i < 12*s+10) (hj : j < 12*s+10) (h : l8_f s i = l8_f s j) : i = j := by
  have hA : ∀ k (z : Bool), pt s k ≠ .inr z := fun k z => by simp [pt]
  rcases l8_cases s i hi with ⟨a, ha, ei, ca⟩ | ⟨ci, ei⟩ | ⟨ci, ei⟩ <;>
  rcases l8_cases s j hj with ⟨b, hb, ej, cb⟩ | ⟨cj, ej⟩ | ⟨cj, ej⟩ <;>
  rw [ei, ej] at h
  · rw [l8_pt_inj s a b ha hb] at h; omega
  · exact absurd h (hA _ _)
  · exact absurd h (hA _ _)
  · exact absurd h.symm (hA _ _)
  · omega
  · simp at h
  · exact absurd h.symm (hA _ _)
  · simp at h
  · omega

theorem to_fin (s : ℕ) (hs : 3 ≤ s) (σ : V s → Perm (V s)) (h : TriRot (G4 s) σ) :
    ∃ τ : Fin (12*s+10) → Perm (Fin (12*s+10)), TriRot (adj (12*s+10)) τ := by
  haveI : NeZero (12*s+8) := ⟨by omega⟩
  have hinj : Function.Injective (fun i : Fin (12*s+10) => l8_f s i.val) :=
    fun i j h => Fin.ext (l8_inj s i.val j.val i.isLt j.isLt h)
  have hcard : Fintype.card (Fin (12*s+10)) = Fintype.card (V s) := by
    rw [Fintype.card_fin, Fintype.card_sum, ZMod.card, Fintype.card_bool]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  exact ⟨_, l8_transfer (Equiv.ofBijective _ hbij) (G4 s) (adj (12*s+10)) (fun i j => l8_adj s hs i j) σ h⟩

theorem genus_twelve_mul_add_ten (s : ℕ) (hs : 3 ≤ s) :
    (genus (12*s+10) : ℤ) = ⌈((((12*s+10 : ℕ) : ℚ) ^ 2 - 9 * ((12*s+10 : ℕ) : ℚ) + 14) / 12)⌉ := by
  obtain ⟨rho, hrho⟩ := exists_rho s hs (phi_facts s hs)
  have hA : rho (.inr false) ≠ .inr false := by rw [hrho]; simp [rhoF]
  have hc : rho.IsCycle := ⟨.inr false, hA, fun v hv => rho_connected s hs rho hrho v hv⟩
  have hb := base_triRot s hs (phi_facts s hs) rho hrho hc
  obtain ⟨σ, hσ⟩ := patched s hs rho hrho hb (fun h a b => flip_triRot h a b)
  obtain ⟨τ, hτ⟩ := to_fin s hs σ hσ
  have hg := genus_of_triRot (12*s+10) (12*s*s+11*s+2) τ hτ (by omega) (by ring)
  rw [hg]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> nlinarith

/-! ### The two sizes below the family: `n = 22` and `n = 34` -/

private def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

theorem formPerm_nxt {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (u : Fin n) (hu : u ∈ l) :
    l.formPerm u = nxt l u := by
  have hi := List.idxOf_lt_length_of_mem hu
  have h := List.formPerm_apply_getElem l hl (l.idxOf u) hi
  rw [List.getElem_idxOf] at h
  rw [h, nxt, List.getD_eq_getElem]

theorem triRot_of_table (n : ℕ) (T : Fin n → List (Fin n))
    (nd : ∀ v, (T v).Nodup ∧ 2 ≤ (T v).length)
    (mem : ∀ v u, u ∈ T v ↔ (v ≠ u ∧ v.val + 1 ≠ u.val ∧ u.val + 1 ≠ v.val))
    (tri : ∀ v, ∀ u ∈ T v, nxt (T (nxt (T v) u)) v = u) :
    TriRot (adj n) (fun v => (T v).formPerm) := by
  have hs : ∀ v u, (T v).formPerm u ≠ u ↔ u ∈ T v := by
    intro v u
    rw [← Equiv.Perm.mem_support, List.support_formPerm_of_nodup _ (nd v).1, List.mem_toFinset]
    intro x hx
    have := (nd v).2
    simp [hx] at this
  refine ⟨fun v => List.isCycle_formPerm (nd v).1 (nd v).2, fun v u => ?_, fun u v h => ?_⟩
  · rw [hs, mem]; rfl
  · have hu : u ∈ T v := (mem v u).2 ⟨h.1.symm, h.2.2, h.2.1⟩
    have hw : nxt (T v) u ∈ T v := by
      rw [← formPerm_nxt _ (nd v).1 _ hu]
      exact (hs v _).1 (fun e => (hs v u).2 hu ((T v).formPerm.injective e))
    have hv : v ∈ T (nxt (T v) u) := by
      rw [mem] at hw ⊢; exact ⟨hw.1.symm, hw.2.2, hw.2.1⟩
    show (T ((T v).formPerm u)).formPerm v = u
    rw [formPerm_nxt _ (nd v).1 _ hu, formPerm_nxt _ (nd _).1 _ hv]
    exact tri v u hu




theorem tri_ten (s : ℕ) (hs : 3 ≤ s) :
    ∃ τ : Fin (12*s+10) → Perm (Fin (12*s+10)), TriRot (adj (12*s+10)) τ := by
  obtain ⟨rho, hrho⟩ := exists_rho s hs (phi_facts s hs)
  have hA : rho (.inr false) ≠ .inr false := by rw [hrho]; simp [rhoF]
  have hc : rho.IsCycle := ⟨.inr false, hA, fun v hv => rho_connected s hs rho hrho v hv⟩
  have hb := base_triRot s hs (phi_facts s hs) rho hrho hc
  obtain ⟨σ, hσ⟩ := patched s hs rho hrho hb (fun h a b => flip_triRot h a b)
  exact to_fin s hs σ hσ

end OMA.PathCompl.C10



namespace OMA.CycBridge
open Equiv OMA.S_oeis_a394083

theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]


theorem pow_mul_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) :
    ∀ j : ℕ, (φ ^ (n * j)) x = x
  | 0 => by simp
  | j + 1 => by rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, pow_mul_fix φ h j]

theorem pow_mod_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) (k : ℕ) :
    (φ ^ k) x = (φ ^ (k % n)) x := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [add_comm, pow_add, Perm.mul_apply, pow_mul_fix φ h]

/-- A permutation without fixed points or 2-cycles, all of whose orbits are triangles except one
orbit of length four, has `(card - 1) / 3` orbits. -/
theorem count_quad {X : Type} [Finite X] (φ : Perm X) (q : X)
    (h1 : ∀ x, φ x ≠ x) (h2 : ∀ x, φ (φ x) ≠ x) (h4 : (φ ^ 4) q = q)
    (h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x) :
    3 * Nat.card (Quotient (Perm.SameCycle.setoid φ)) + 1 = Nat.card X := by
  classical
  have hfin := Fintype.ofFinite X
  let S := Perm.SameCycle.setoid φ
  have hpow : ∀ (k : ℕ) (x : X), (Quotient.mk S ((φ ^ k) x)) = Quotient.mk S x := fun k x =>
    Quotient.sound ((Perm.sameCycle_pow_left).2 (Perm.SameCycle.refl _ _))
  have hq4 : ∀ x, φ.SameCycle q x → (φ ^ 4) x = x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx.exists_nat_pow_eq
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, h4]
  have hout : ∀ c : Quotient S, Quotient.mk S c.out = c := Quotient.out_eq
  let c0 : Quotient S := Quotient.mk S q
  let o := c0.out
  have ho : φ.SameCycle q o := (Quotient.exact (hout c0)).symm
  have ho4 := hq4 o ho
  -- the three powers below 3 differ from the third power on the quad orbit
  have hsimp : ∀ x : X, (φ ^ 4) x = x →
      (φ ^ 3) x ≠ x ∧ (φ ^ 3) x ≠ φ x ∧ (φ ^ 3) x ≠ φ (φ x) := by
    intro x hx
    have e4 : φ ((φ ^ 3) x) = x := by rw [← Perm.mul_apply, ← pow_succ']; exact hx
    have e3 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
    refine ⟨fun e => h1 x (by rw [e] at e4; exact e4), fun e => ?_, fun e => ?_⟩
    · rw [e3] at e
      exact h2 x (φ.injective e)
    · rw [e3] at e
      exact h1 x (φ.injective (φ.injective e))
  let m := (φ ^ 3) o
  let g : Quotient S × Fin 3 → X := fun c => (φ ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (φ ^ i.val) c.out = (φ ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (φ.injective e)
             | exact h1 x (φ.injective e).symm)
    rw [hij]
  have gne : ∀ c, g c ≠ m := by
    rintro ⟨c, i⟩ e
    change (φ ^ i.val) c.out = (φ ^ 3) o at e
    have hc : c = c0 := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hc
    obtain ⟨n1, n2, n3⟩ := hsimp o ho4
    fin_cases i
    · exact n1 (by simpa using e.symm)
    · exact n2 (by simpa using e.symm)
    · exact n3 (by simpa [pow_succ, Perm.mul_apply] using e.symm)
  have gsurj : ∀ p, p ≠ m → ∃ c, g c = p := by
    intro p hp
    let c := Quotient.mk S p
    have hsc : φ.SameCycle c.out p := Quotient.exact (hout c)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    by_cases hqc : φ.SameCycle q c.out
    · have hcc : c = c0 := by
        rw [← hout c]; exact (Quotient.sound hqc).symm
      have h4c := hq4 _ hqc
      rw [pow_mod_fix φ h4c] at hk
      have hlt : k % 4 < 4 := Nat.mod_lt _ (by omega)
      by_cases h3' : k % 4 = 3
      · exfalso; apply hp
        rw [← hk, h3']
        show (φ ^ 3) c.out = (φ ^ 3) c0.out
        rw [hcc]
      · exact ⟨(c, ⟨k % 4, by omega⟩), hk⟩
    · have h3c := h3 _ hqc
      rw [pow_mod_fix φ h3c] at hk
      exact ⟨(c, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), hk⟩
  let g' : Quotient S × Fin 3 → {x : X // x ≠ m} := fun c => ⟨g c, gne c⟩
  have hbij : Function.Bijective g' := by
    refine ⟨fun a b e => ginj (congrArg Subtype.val e), fun p => ?_⟩
    obtain ⟨c, hc⟩ := gsurj p.1 p.2
    exact ⟨c, Subtype.ext hc⟩
  have hc := Nat.card_eq_of_bijective g' hbij
  rw [Nat.card_prod, Nat.card_fin] at hc
  have hsub : Nat.card {x : X // x ≠ m} + 1 = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨m⟩
    omega
  have hS : Nat.card (Quotient (Perm.SameCycle.setoid φ)) = Nat.card (Quotient S) := rfl
  omega

/-- Adjacency in the complement of the path `0, 1, …, n-1`. -/
private def A (n : ℕ) (v u : Fin n) : Prop := v ≠ u ∧ v.val + 1 ≠ u.val ∧ u.val + 1 ≠ v.val

/-- The edge `{0, n-1}` that closes the path into the cycle. -/
private def Del (n : ℕ) (v u : Fin n) : Prop := (v.val = 0 ∧ u.val = n - 1) ∨ (v.val = n - 1 ∧ u.val = 0)

theorem cadj_iff {n : ℕ} (hn : 3 ≤ n) (v u : Fin n) :
    (v ≠ u ∧ (v.val + 1) % n ≠ u.val ∧ (u.val + 1) % n ≠ v.val) ↔ (A n v u ∧ ¬ Del n v u) := by
  have hv := v.isLt
  have hu := u.isLt
  rw [next_eq hv, next_eq hu]
  simp only [A, Del, ne_eq, Fin.ext_iff]
  split_ifs <;> omega

open Classical in
/-- The rotation at `v` with the deleted neighbour skipped. -/
private noncomputable def rho {n : ℕ} (τ : Fin n → Perm (Fin n)) (v u : Fin n) : Fin n :=
  if Del n v (τ v u) then τ v (τ v u) else τ v u

/-- A triangular rotation system of the path complement, with the edge joining the ends of the
path deleted, is a rotation system of the cycle complement with one face of length four and all
other faces triangles. -/
theorem cycle_of_tri {n : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ A n v u)
    (tri : ∀ u v, A n u v → τ (τ v u) v = u) :
    ∃ r : Perm (Dart n), IsRotation r ∧ 3 * faces r + 1 = n * (n - 3) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have Asymm : ∀ {a b : Fin n}, A n a b → A n b a := fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  have Anext : ∀ {v u : Fin n}, A n v u → A n v (τ v u) := by
    intro v u h
    have h1 : τ v u ≠ u := (supp v u).2 h
    exact (supp v _).1 (fun e => h1 ((τ v).injective e))
  have Dunique : ∀ {v x y : Fin n}, Del n v x → Del n v y → x = y := by
    intro v x y hx hy
    apply Fin.ext
    simp only [Del] at hx hy
    omega
  have rho_ok : ∀ v u, A n v u → ¬ Del n v u → A n v (rho τ v u) ∧ ¬ Del n v (rho τ v u) := by
    intro v u h _
    unfold rho
    by_cases hx : Del n v (τ v u)
    · rw [if_pos hx]
      have hA1 := Anext h
      refine ⟨Anext hA1, fun hy => ?_⟩
      exact (supp v _).2 hA1 (Dunique hx hy).symm
    · rw [if_neg hx]
      exact ⟨Anext h, hx⟩
  have rho_inj : ∀ v a b, ¬ Del n v a → ¬ Del n v b → rho τ v a = rho τ v b → a = b := by
    intro v a b ha hb e
    unfold rho at e
    by_cases hx : Del n v (τ v a) <;> by_cases hy : Del n v (τ v b) <;>
      simp only [hx, hy, ↓reduceIte] at e
    · exact (τ v).injective ((τ v).injective e)
    · exact (hb (by rw [← (τ v).injective e]; exact hx)).elim
    · exact (ha (by rw [(τ v).injective e]; exact hy)).elim
    · exact (τ v).injective e
  have hd : ∀ d : Dart n, A n d.val.1 d.val.2 ∧ ¬ Del n d.val.1 d.val.2 :=
    fun d => (cadj_iff hn3 _ _).1 d.property
  let r0 : Dart n → Dart n := fun d =>
    ⟨(d.val.1, rho τ d.val.1 d.val.2), (cadj_iff hn3 _ _).2 (rho_ok _ _ (hd d).1 (hd d).2)⟩
  have r0inj : Function.Injective r0 := by
    intro a b e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h1 : a.val.1 = b.val.1 := e'.1
    have h2 : rho τ a.val.1 a.val.2 = rho τ b.val.1 b.val.2 := e'.2
    rw [h1] at h2
    have h3 := rho_inj _ _ _ (by rw [← h1]; exact (hd a).2) (hd b).2 h2
    exact Subtype.ext (Prod.ext h1 h3)
  obtain ⟨r, hr⟩ : ∃ r : Perm (Dart n), ∀ d, (r d).val = (d.val.1, rho τ d.val.1 d.val.2) :=
    ⟨Equiv.ofBijective r0 (Finite.injective_iff_bijective.mp r0inj), fun d => rfl⟩
  -- the rotation
  have rot : IsRotation r := by
    refine ⟨fun d => by rw [hr], fun d e hde => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, d.val.1 = v := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, d.val.2 = a := ⟨_, rfl⟩
    have hAa : A n v a := by rw [← hv, ← ha]; exact (hd d).1
    have nb : ∀ i : ℕ, A n v ((τ v ^ i) a) := by
      intro i
      induction i with
      | zero => exact hAa
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact Anext ih
    have key : ∀ i : ℕ,
        (¬ Del n v ((τ v ^ i) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ i) a)) ∧
        (¬ Del n v ((τ v ^ (i + 1)) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ (i + 1)) a)) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => ⟨0, by simp only [pow_zero, Perm.one_apply]; exact Prod.ext hv ha⟩,
          fun h => ⟨1, ?_⟩⟩
        simp only [zero_add, pow_one] at h ⊢
        rw [hr, hv, ha]
        unfold rho
        rw [if_neg h]
      | succ i ih =>
        refine ⟨ih.2, fun h => ?_⟩
        by_cases hy : Del n v ((τ v ^ (i + 1)) a)
        · have hx : ¬ Del n v ((τ v ^ i) a) := by
            intro hx
            have h3 := Dunique hx hy
            rw [pow_succ', Perm.mul_apply] at h3
            exact (supp v _).2 (nb i) h3.symm
          obtain ⟨j, hj⟩ := ih.1 hx
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ i) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ i), ← pow_succ', if_pos hy, pow_succ' _ (i + 1),
              Perm.mul_apply]
          rw [h4]
        · obtain ⟨j, hj⟩ := ih.2 hy
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ (i + 1)) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ (i + 1)), ← pow_succ', if_neg h]
          rw [h4]
    obtain ⟨b, hb⟩ : ∃ b, e.val.2 = b := ⟨_, rfl⟩
    have he1 : e.val.1 = v := hde ▸ hv
    have hAb : A n v b := by rw [← he1, ← hb]; exact (hd e).1
    have hDb : ¬ Del n v b := by rw [← he1, ← hb]; exact (hd e).2
    obtain ⟨i, hi⟩ := (cyc v).exists_pow_eq ((supp v a).2 hAa) ((supp v b).2 hAb)
    obtain ⟨j, hj⟩ := (key i).1 (by rw [hi]; exact hDb)
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [hj, hi]
    exact Prod.ext he1.symm hb.symm
  -- the faces
  refine ⟨r, rot, ?_⟩
  have hφ : ∀ x : Dart n, ((r * reversal n) x).val = (x.val.2, rho τ x.val.2 x.val.1) := by
    intro x
    rw [Perm.mul_apply, hr]
    rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin n × Fin n → Fin n × Fin n, ∀ p, F p = (p.2, τ p.2 p.1) :=
    ⟨_, fun _ => rfl⟩
  have T2 : ∀ p : Fin n × Fin n, A n p.1 p.2 → F (F (F p)) = p := by
    rintro ⟨u, v⟩ h
    have t1 := tri u v h
    have t2 := tri v (τ v u) (Anext (Asymm h))
    rw [t1] at t2
    rw [hF, hF, hF]
    simp only [t1, t2]
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin n, N.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have hAzN : A n z N := by simp only [A, ne_eq, Fin.ext_iff, hz, hN]; omega
  have DzN : Del n z N := Or.inl ⟨hz, hN⟩
  have DNz : Del n N z := Or.inr ⟨hN, hz⟩
  obtain ⟨c, hc⟩ : ∃ c, τ N z = c := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, τ z N = d := ⟨_, rfl⟩
  have hANc : A n N c := hc ▸ Anext (Asymm hAzN)
  have hAzd : A n z d := hdd ▸ Anext hAzN
  have ncz : ¬ Del n c z := by
    have := hANc.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nzd : ¬ Del n z d := by
    have h1 : τ z N ≠ N := (supp z N).2 hAzN
    rw [hdd] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have ndN : ¬ Del n d N := by
    have := hAzd.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nNc : ¬ Del n N c := by
    have h1 : τ N z ≠ z := (supp N z).2 (Asymm hAzN)
    rw [hc] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have f2 : F (N, c) = (c, z) := by
    rw [hF]; have := tri z N hAzN; rw [hc] at this; simp only [this]
  have f1 : F (z, N) = (N, c) := by rw [hF, hc]
  have f3 : F (c, z) = (z, N) := by have := T2 (z, N) hAzN; rwa [f1, f2] at this
  have f4 : F (N, z) = (z, d) := by rw [hF, hdd]
  have f5 : F (z, d) = (d, N) := by
    rw [hF]; have := tri N z (Asymm hAzN); rw [hdd] at this; simp only [this]
  have f6 : F (d, N) = (N, z) := by have := T2 (N, z) (Asymm hAzN); rwa [f4, f5] at this
  have g3 : τ z c = N := by have := congrArg Prod.snd f3; rwa [hF] at this
  have g2 : τ c N = z := by have := congrArg Prod.snd f2; rwa [hF] at this
  have g5 : τ d z = N := by have := congrArg Prod.snd f5; rwa [hF] at this
  have g6 : τ N d = z := by have := congrArg Prod.snd f6; rwa [hF] at this
  have r1 : rho τ z c = d := by unfold rho; rw [g3, if_pos DzN, hdd]
  have r2 : rho τ d z = N := by unfold rho; rw [g5, if_neg ndN]
  have r3 : rho τ N d = c := by unfold rho; rw [g6, if_pos DNz, hc]
  have r4 : rho τ c N = z := by unfold rho; rw [g2, if_neg ncz]
  set φ := r * reversal n with hφdef
  have q1 : ∀ x : Dart n, x.val = (c, z) → (φ x).val = (z, d) := by
    intro x hx; rw [hφ, hx]; simp only [r1]
  have q2 : ∀ x : Dart n, x.val = (z, d) → (φ x).val = (d, N) := by
    intro x hx; rw [hφ, hx]; simp only [r2]
  have q3 : ∀ x : Dart n, x.val = (d, N) → (φ x).val = (N, c) := by
    intro x hx; rw [hφ, hx]; simp only [r3]
  have q4 : ∀ x : Dart n, x.val = (N, c) → (φ x).val = (c, z) := by
    intro x hx; rw [hφ, hx]; simp only [r4]
  let InQ : Fin n × Fin n → Prop := fun p => p = (c, z) ∨ p = (z, d) ∨ p = (d, N) ∨ p = (N, c)
  have delpair : ∀ p : Fin n × Fin n, Del n p.1 p.2 → p = (z, N) ∨ p = (N, z) := by
    rintro ⟨u, v⟩ h
    simp only [Del] at h
    simp only [Prod.mk.injEq, Fin.ext_iff, hz, hN]
    omega
  have Lnq : ∀ x : Dart n, ¬ InQ x.val → (φ x).val = F x.val ∧ ¬ InQ (φ x).val := by
    intro x hx
    have hp := hd x
    have t := T2 x.val hp.1
    have hnd : ¬ Del n (F x.val).1 (F x.val).2 := by
      intro h
      rcases delpair _ h with e | e
      · rw [e, f1, f2] at t; exact hx (Or.inl t.symm)
      · rw [e, f4, f5] at t; exact hx (Or.inr (Or.inr (Or.inl t.symm)))
    have hval : (φ x).val = F x.val := by
      rw [hφ, hF]
      rw [hF] at hnd
      unfold rho
      rw [if_neg hnd]
    refine ⟨hval, fun hq => ?_⟩
    rw [hval] at hq
    rcases hq with e | e | e | e
    · rw [e, f3, f1] at t; exact hx (Or.inr (Or.inr (Or.inr t.symm)))
    · rw [e, f5, f6] at t; exact hp.2 (by rw [← t]; exact DNz)
    · rw [e, f6, f4] at t; exact hx (Or.inr (Or.inl t.symm))
    · rw [e, f2, f3] at t; exact hp.2 (by rw [← t]; exact DzN)
  obtain ⟨q, hqv⟩ : ∃ q : Dart n, q.val = (c, z) :=
    ⟨⟨(c, z), (cadj_iff hn3 _ _).2 ⟨by show A n c z; rw [← g2]; exact Anext (Asymm hANc), ncz⟩⟩,
      rfl⟩
  have e1 := q1 q hqv
  have e2 := q2 _ e1
  have e3 := q3 _ e2
  have e4 := q4 _ e3
  have h4 : (φ ^ 4) q = q := by
    apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
    rw [e4, hqv]
  have h1 : ∀ x, φ x ≠ x := by
    intro x e
    have h := congrArg (fun y : Dart n => y.val.1) e
    simp only [hφ] at h
    exact (hd x).1.1 h.symm
  have h2 : ∀ x, φ (φ x) ≠ x := by
    intro x e
    by_cases hx : InQ x.val
    · rcases hx with hx | hx | hx | hx
      · have h := q2 _ (q1 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q3 _ (q2 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
      · have h := q4 _ (q3 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q1 _ (q4 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
    · obtain ⟨v1, n1⟩ := Lnq x hx
      obtain ⟨v2, -⟩ := Lnq _ n1
      rw [e, v1] at v2
      have t := T2 x.val (hd x).1
      rw [← v2, hF] at t
      exact (hd x).1.1 (congrArg Prod.fst t).symm
  have h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x := by
    intro x hx
    by_cases hQ : InQ x.val
    · exfalso
      apply hx
      rcases hQ with h | h | h | h
      · refine ⟨((0 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_zero, Perm.one_apply, hqv, h]
      · refine ⟨((1 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_one, e1, h]
      · refine ⟨((2 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e2, h]
      · refine ⟨((3 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e3, h]
    · obtain ⟨v1, n1⟩ := Lnq x hQ
      obtain ⟨v2, n2⟩ := Lnq _ n1
      obtain ⟨v3, -⟩ := Lnq _ n2
      apply Subtype.ext
      have h33 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
      rw [h33, v3, v2, v1]
      exact T2 x.val (hd x).1
  have hc4 := count_quad φ q h1 h2 h4 h3
  rw [dart_card hn] at hc4
  exact hc4

theorem cycle_of_triRot {n : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ OMA.PathCompl.adj n v u)
    (tri : ∀ u v, OMA.PathCompl.adj n u v → τ (τ v u) v = u) :
    ∃ r : Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 1) / 3 := by
  obtain ⟨r, hr, hf⟩ := cycle_of_tri hn τ cyc supp tri
  exact ⟨r, hr, by omega⟩

/-- The residues `2`, `10` and `11` of the open step, from the triangular embeddings of the
path complements. -/
theorem two_ten_eleven : ∀ n : ℕ, 11 ≤ n →
    n ∉ ([11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 32, 34, 39, 42] : List ℕ) →
    (n % 12 = 2 ∨ n % 12 = 10 ∨ n % 12 = 11) →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 1) / 3 := by
  intro n hn hl hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  rcases hr with h | h | h
  · obtain ⟨s, rfl⟩ : ∃ s, n = 12 * s + 2 := ⟨n / 12, by omega⟩
    obtain ⟨τ, hτ⟩ := OMA.PathCompl.C2.tri_two s (by omega)
    exact cycle_of_triRot (by omega) τ hτ.cyc hτ.supp hτ.tri
  · obtain ⟨s, rfl⟩ : ∃ s, n = 12 * s + 10 := ⟨n / 12, by omega⟩
    obtain ⟨τ, hτ⟩ := OMA.PathCompl.C10.tri_ten s (by omega)
    exact cycle_of_triRot (by omega) τ hτ.cyc hτ.supp hτ.tri
  · obtain ⟨s, rfl⟩ : ∃ s, n = 12 * s + 9 + 2 := ⟨n / 12, by omega⟩
    obtain ⟨τ, hτ⟩ := OMA.PathCompl.C2.tri_eleven s (by omega)
    exact cycle_of_triRot (by omega) τ hτ.cyc hτ.supp hτ.tri

end OMA.CycBridge

namespace OMA.R_oeis_a394083_R1_H3_R1_H1_R1

open OMA.S_oeis_a394083

/-- The orders n % 24 = 7. -/
def H1 : Prop :=
  ∀ n : ℕ, 31 ≤ n → n % 24 = 7 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 1) / 3

/-- The orders n % 24 = 19. -/
def H2 : Prop :=
  ∀ n : ℕ, 31 ≤ n → n % 24 = 19 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 1) / 3

theorem main : H1 → H2 → OMA.R_oeis_a394083_R1_H3_R1.H1 := by
  intro h1 h2 n hn hl hr
  rcases hr with h | h | h | h
  · exact OMA.CycBridge.two_ten_eleven n hn hl (Or.inl h)
  · have hl' := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl'
    rcases (show n % 24 = 7 ∨ n % 24 = 19 by omega) with e | e
    · exact h1 n (by omega) e
    · exact h2 n (by omega) e
  · exact OMA.CycBridge.two_ten_eleven n hn hl (Or.inr (Or.inl h))
  · exact OMA.CycBridge.two_ten_eleven n hn hl (Or.inr (Or.inr h))

end OMA.R_oeis_a394083_R1_H3_R1_H1_R1
