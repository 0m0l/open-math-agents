import OMAStatements.S_mo_154628

open OMA.S_mo_154628

namespace OMA.P_mo_154628

section Helpers

variable {R X Y Z : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]

def upperShear (x : Y →ₗ[R] X) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1 + x p.2, p.2)
  invFun p := (p.1 - x p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r p := by ext <;> simp

def lowerShear (y : X →ₗ[R] Y) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1, y p.1 + p.2)
  invFun p := (p.1, p.2 - y p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r p := by ext <;> simp

def diagEquiv (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (a p.1, b p.2)
  invFun p := (a.symm p.1, b.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp
  map_smul' r p := by simp

@[simp]
lemma upperShear_apply (x : Y →ₗ[R] X) (p : X × Y) :
    upperShear x p = (p.1 + x p.2, p.2) := rfl

@[simp]
lemma lowerShear_apply (y : X →ₗ[R] Y) (p : X × Y) :
    lowerShear y p = (p.1, y p.1 + p.2) := rfl

@[simp]
lemma diagEquiv_apply (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (p : X × Y) :
    diagEquiv a b p = (a p.1, b p.2) := rfl

@[simp]
lemma upperShear_zero : upperShear (0 : Y →ₗ[R] X) = 1 := by
  ext p <;> simp

@[simp]
lemma lowerShear_zero : lowerShear (0 : X →ₗ[R] Y) = 1 := by
  ext p <;> simp

@[simp]
lemma diagEquiv_one : diagEquiv (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) = 1 := by
  ext p <;> simp

lemma upperShear_add (x₁ x₂ : Y →ₗ[R] X) :
    upperShear (x₁ + x₂) = upperShear x₁ * upperShear x₂ := by
  ext p <;> simp <;> abel

lemma lowerShear_add (y₁ y₂ : X →ₗ[R] Y) :
    lowerShear (y₁ + y₂) = lowerShear y₁ * lowerShear y₂ := by
  ext p <;> simp <;> abel

lemma diagEquiv_mul (a₁ a₂ : X ≃ₗ[R] X) (b₁ b₂ : Y ≃ₗ[R] Y) :
    diagEquiv (a₁ * a₂) (b₁ * b₂) = diagEquiv a₁ b₁ * diagEquiv a₂ b₂ := by
  ext p <;> simp

lemma diagEquiv_mul_upperShear (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    diagEquiv a b * upperShear x = upperShear (act a b x) * diagEquiv a b := by
  ext p
  · simp [act]
  · simp

lemma diagEquiv_mul_lowerShear (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) :
    diagEquiv a b * lowerShear y = lowerShear (act b a y) * diagEquiv a b := by
  ext p
  · simp
  · simp [act]

lemma upperShear_mul_diagEquiv (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    upperShear x * diagEquiv a b = diagEquiv a b * upperShear (act a⁻¹ b⁻¹ x) := by
  have h := diagEquiv_mul_upperShear a b (act a⁻¹ b⁻¹ x)
  have hact : act a b (act a⁻¹ b⁻¹ x) = x := by
    ext n
    change a (a.symm (x (b (b.symm n)))) = x n
    simp
  rw [hact] at h
  exact h.symm

lemma ldu_apply (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) (m : X) (n : Y) :
    (lowerShear y * diagEquiv a b * upperShear x) (m, n) =
      (a (m + x n), y (a (m + x n)) + b n) := by
  simp [mul_assoc]

lemma ldu_transfer_eq (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y)
    (ha : ∀ m, a m = m + x (y m)) (hb : ∀ n, b n = n + y (x n)) :
    upperShear x * lowerShear y =
      lowerShear (y.comp a.symm.toLinearMap) * diagEquiv a b⁻¹ *
        upperShear (a.symm.toLinearMap.comp x) := by
  ext p
  · rcases p with ⟨m, n⟩
    simp [ha m]
    abel
  · rcases p with ⟨m, n⟩
    have hkey : y (a.symm (x n)) + b.symm n = n := by
      apply b.injective
      rw [map_add, b.apply_symm_apply]
      have hba : b (y (a.symm (x n))) = y (x n) := by
        rw [hb, ← map_add, ← ha (a.symm (x n)), a.apply_symm_apply]
      rw [hba, hb n]
      abel
    simp [add_assoc]
    exact hkey.symm

lemma separated_symm (h : Separated R X Y) : Separated R Y X := by
  intro y x
  let f : X →ₗ[R] X := LinearMap.id + x.comp y
  have hf : Function.Bijective f := h x y
  let a : X ≃ₗ[R] X := { f, Equiv.ofBijective f hf with }
  have ha : ∀ m, a m = m + x (y m) := fun _ => rfl
  let g : Y →ₗ[R] Y := LinearMap.id + y.comp x
  let k : Y →ₗ[R] Y := LinearMap.id - y.comp (a.symm.toLinearMap.comp x)
  rw [Function.bijective_iff_has_inverse]
  refine ⟨k, ?_, ?_⟩
  · intro n
    have hax : x (n + y (x n)) = a (x n) := by
      simp [ha, map_add]
    change (n + y (x n)) - y (a.symm (x (n + y (x n)))) = n
    rw [hax, a.symm_apply_apply]
    abel
  · intro n
    let m := a.symm (x n)
    have hm : m + x (y m) = x n := by
      simpa [ha] using a.apply_symm_apply (x n)
    have hxm : x (y m) = x n - m := eq_sub_of_add_eq' hm
    change (n - y m) + y (x (n - y m)) = n
    rw [map_sub, hxm, sub_sub_cancel]
    abel

lemma separated_congr_left {X' : Type*} [AddCommGroup X'] [Module R X']
    (e : X ≃ₗ[R] X') (h : Separated R X Y) : Separated R X' Y := by
  intro x' y'
  have h1 : Function.Bijective (fun m => m + (e.symm.toLinearMap.comp x') ((y'.comp e.toLinearMap) m)) :=
    h (e.symm.toLinearMap.comp x') (y'.comp e.toLinearMap)
  have hcomp : (fun m' => m' + x' (y' m')) =
      e ∘ (fun m => m + (e.symm.toLinearMap.comp x') ((y'.comp e.toLinearMap) m)) ∘ e.symm := by
    ext m'
    simp
  rw [hcomp]
  exact e.bijective.comp (h1.comp e.symm.bijective)

lemma separated_prod_left (hX : Separated R X Y) (hZ : Separated R Z Y) :
    Separated R (X × Z) Y := by
  intro x y
  let x1 : Y →ₗ[R] X := (LinearMap.fst R X Z).comp x
  let x2 : Y →ₗ[R] Z := (LinearMap.snd R X Z).comp x
  let y1 : X →ₗ[R] Y := y.comp (LinearMap.inl R X Z)
  let y2 : Z →ₗ[R] Y := y.comp (LinearMap.inr R X Z)
  let a_lin : X →ₗ[R] X := LinearMap.id + x1.comp y1
  let a : X ≃ₗ[R] X := { a_lin, Equiv.ofBijective a_lin (hX x1 y1) with }
  let x2' : Y →ₗ[R] Z := x2.comp (LinearMap.id - y1.comp (a.symm.toLinearMap.comp x1))
  let b_lin : Z →ₗ[R] Z := LinearMap.id + x2'.comp y2
  let b : Z ≃ₗ[R] Z := { b_lin, Equiv.ofBijective b_lin (hZ x2' y2) with }
  let u : Z →ₗ[R] X := a.symm.toLinearMap.comp (x1.comp y2)
  let v : X →ₗ[R] Z := x2.comp (y1.comp a.symm.toLinearMap)
  have hfact : (fun p : X × Z => p + x (y p)) =
      (lowerShear v ∘ diagEquiv a b ∘ upperShear u) := by
    ext p
    · rcases p with ⟨m, k⟩
      have hyp : y (m, k) = y1 m + y2 k := by
        have hmk : (m, k) = LinearMap.inl R X Z m + LinearMap.inr R X Z k := by simp
        rw [hmk, map_add]
        rfl
      have ha_app : a (m + u k) = m + x1 (y1 m) + x1 (y2 k) := by
        rw [map_add]
        change (m + x1 (y1 m)) + a (a.symm (x1 (y2 k))) = _
        rw [a.apply_symm_apply]
      dsimp
      rw [hyp, map_add, Prod.fst_add]
      change m + (x1 (y1 m) + x1 (y2 k)) = a (m + u k)
      rw [ha_app, add_assoc]
    · rcases p with ⟨m, k⟩
      have hyp : y (m, k) = y1 m + y2 k := by
        have hmk : (m, k) = LinearMap.inl R X Z m + LinearMap.inr R X Z k := by simp
        rw [hmk, map_add]
        rfl
      have ha_app : a (m + u k) = m + x1 (y1 m) + x1 (y2 k) := by
        rw [map_add]
        change (m + x1 (y1 m)) + a (a.symm (x1 (y2 k))) = _
        rw [a.apply_symm_apply]
      have hv : v (a (m + u k)) = x2 (y1 m) + x2 (y1 (a.symm (x1 (y2 k)))) := by
        dsimp [v]
        rw [a.symm_apply_apply, map_add, map_add]
        rfl
      have hb : b k = k + x2 (y2 k) - x2 (y1 (a.symm (x1 (y2 k)))) := by
        change k + x2 (y2 k - y1 (a.symm (x1 (y2 k)))) = _
        rw [map_sub]
        abel
      dsimp
      rw [hyp, map_add, Prod.snd_add]
      change k + (x2 (y1 m) + x2 (y2 k)) = v (a (m + u k)) + b k
      rw [hv, hb]
      abel
  rw [hfact]
  exact (lowerShear v).bijective.comp ((diagEquiv a b).bijective.comp (upperShear u).bijective)

lemma part3 (hloc : IsLocalRing (Module.End R X))
    (hno : ∀ (x : Y →ₗ[R] X) (y : X →ₗ[R] Y), x.comp y ≠ LinearMap.id) :
    Separated R X Y := by
  intro x y
  change Function.Bijective ((1 : Module.End R X) + x.comp y)
  rw [← Module.End.isUnit_iff]
  by_contra hnu
  have hsum : -(x.comp y) + ((1 : Module.End R X) + x.comp y) = 1 := by abel
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · let u := hu.unit
    let y' : X →ₗ[R] Y := y.comp (-u.inv)
    apply hno x y'
    have h1 : x.comp y' = (x.comp y).comp (-u.inv) := rfl
    have h2 : (x.comp y).comp (-u.inv) =
        (-(x.comp y)).comp u.inv := by
      ext m
      simp
    rw [h1, h2]
    change u.val * u.inv = LinearMap.id
    simp [Module.End.one_eq_id]
  · exact hnu hu

lemma separated_single_pi {κ : Type*} [Fintype κ] (N : κ → Type*)
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, IsLocalRing (Module.End R (N j))]
    (hloc : IsLocalRing (Module.End R X))
    (hno : ∀ j, ¬ Nonempty (X ≃ₗ[R] N j)) :
    Separated R X (∀ j, N j) := by
  classical
  apply part3 hloc
  intro x y hxy
  have hsum : ∑ j : κ, (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y) =
      (1 : Module.End R X) := by
    ext m
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, ← map_sum, LinearMap.sum_single_apply]
    exact LinearMap.congr_fun hxy m
  have hu : IsUnit (∑ j : κ, (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y)) := by
    rw [hsum]
    exact isUnit_one
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum hu
  let u := hj.unit
  let f : N j →ₗ[R] X := u.inv.comp (x.comp (LinearMap.single R N j))
  let g : X →ₗ[R] N j := (LinearMap.proj j).comp y
  have hfg : f.comp g = LinearMap.id := by
    change u.inv * u.val = 1
    exact u.inv_mul
  let e : Module.End R (N j) := g.comp f
  have he2 : e * e = e := by
    change g.comp (f.comp g |>.comp f) = g.comp f
    rw [hfg, LinearMap.id_comp]
  have he0 : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he2, sub_self]
  have hadd : e + (1 - e) = 1 := by abel
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with he | h1e
  · have h1e0 : 1 - e = 0 := by
      have := congrArg (fun z => he.unit.inv * z) he0
      simpa [← mul_assoc] using this
    have hgf : g.comp f = LinearMap.id := (sub_eq_zero.mp h1e0).symm
    exact hno j ⟨{ g with
      invFun := f,
      left_inv := fun m => LinearMap.congr_fun hfg m,
      right_inv := fun n => LinearMap.congr_fun hgf n }⟩
  · have he_zero : e = 0 := by
      have := congrArg (fun z => z * h1e.unit.inv) he0
      simpa [mul_assoc] using this
    have hid0 : (1 : Module.End R X) = 0 := by
      calc (1 : Module.End R X) = f.comp g := hfg.symm
        _ = (f.comp g).comp (f.comp g) := by rw [hfg, LinearMap.id_comp]
        _ = f.comp (e.comp g) := rfl
        _ = 0 := by rw [he_zero]; ext; simp
    exact one_ne_zero hid0

lemma separated_finset {ι κ : Type*} [Fintype κ] (M : ι → Type*) (N : κ → Type*)
    [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
    [∀ i, Module R (M i)] [∀ j, Module R (N j)]
    [∀ i, IsLocalRing (Module.End R (M i))] [∀ j, IsLocalRing (Module.End R (N j))]
    (hno : ∀ i j, ¬ Nonempty (M i ≃ₗ[R] N j)) :
    ∀ s : Finset ι, Separated R (∀ i : ↥s, M i.1) (∀ j, N j) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y
    haveI : Subsingleton (∀ i : ↥(∅ : Finset ι), M i.1) :=
      ⟨fun a b => funext fun ⟨i, hi⟩ => absurd hi (by simp)⟩
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
  | @insert a s ha ih =>
    let e : (∀ i : ↥(insert a s), M i.1) ≃ₗ[R] M a × (∀ i : ↥s, M i.1) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : a = i.1 then h ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left (Ne.symm h)⟩
        left_inv := fun f => by
          funext ⟨i, hi⟩
          by_cases h : a = i
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, g⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨i, hi⟩
            have hne : a ≠ i := fun h => ha (h ▸ hi)
            simp [hne]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : Separated R (M a) (∀ j, N j) := separated_single_pi N inferInstance (hno a)
    exact separated_congr_left e.symm (separated_prod_left h1 ih)

lemma part1 :
    ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ι → Type*) (N : κ → Type*)
      [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
      [∀ i, Module R (M i)] [∀ j, Module R (N j)]
      [∀ i, IsLocalRing (Module.End R (M i))] [∀ j, IsLocalRing (Module.End R (N j))],
      (∀ i j, ¬ Nonempty (M i ≃ₗ[R] N j)) → Separated R (∀ i, M i) (∀ j, N j) := by
  intro ι κ _ _ M N _ _ _ _ _ _ hno
  let e : (∀ i : ↥(Finset.univ : Finset ι), M i.1) ≃ₗ[R] (∀ i, M i) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i => f i.1
      left_inv := fun f => rfl
      right_inv := fun f => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact separated_congr_left e (separated_finset M N hno Finset.univ)

lemma ldu_exists (hsep : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) :
    ∃ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y),
      g = lowerShear y * diagEquiv a b * upperShear x := by
  let g11 : X →ₗ[R] X := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
  let g12 : Y →ₗ[R] X := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))
  let g21 : X →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
  let g22 : Y →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))
  let h11 : X →ₗ[R] X := (LinearMap.fst R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inl R X Y))
  let h12 : Y →ₗ[R] X := (LinearMap.fst R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inr R X Y))
  let h21 : X →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inl R X Y))
  have hcomp1 : Function.Bijective (h11 ∘ g11) := by
    have heq : (h11 ∘ g11) = fun m => m + (-h12) (g21 m) := by
      ext m
      have hm : g.symm (g (m, 0)) = (m, 0) := g.symm_apply_apply (m, 0)
      have hm1 : (g.symm (g (m, 0))).1 = m := congrArg Prod.fst hm
      have hgm : g (m, 0) = (g11 m, g21 m) := rfl
      have hsplit : (g11 m, g21 m) = LinearMap.inl R X Y (g11 m) + LinearMap.inr R X Y (g21 m) := by
        simp
      rw [hgm, hsplit, map_add] at hm1
      change h11 (g11 m) + h12 (g21 m) = m at hm1
      change (h11 ∘ g11) m = m + -(h12 (g21 m))
      rw [← sub_eq_add_neg]
      exact eq_sub_of_add_eq hm1
    rw [heq]
    exact hsep (-h12) g21
  have hcomp2 : Function.Bijective (g11 ∘ h11) := by
    have heq : (g11 ∘ h11) = fun m => m + (-g12) (h21 m) := by
      ext m
      have hm : g (g.symm (m, 0)) = (m, 0) := g.apply_symm_apply (m, 0)
      have hm1 : (g (g.symm (m, 0))).1 = m := congrArg Prod.fst hm
      have hgm : g.symm (m, 0) = (h11 m, h21 m) := rfl
      have hsplit : (h11 m, h21 m) = LinearMap.inl R X Y (h11 m) + LinearMap.inr R X Y (h21 m) := by
        simp
      rw [hgm, hsplit, map_add] at hm1
      change g11 (h11 m) + g12 (h21 m) = m at hm1
      change (g11 ∘ h11) m = m + -(g12 (h21 m))
      rw [← sub_eq_add_neg]
      exact eq_sub_of_add_eq hm1
    rw [heq]
    exact hsep (-g12) h21
  have hg11 : Function.Bijective g11 :=
    ⟨hcomp1.1.of_comp, hcomp2.2.of_comp⟩
  let a : X ≃ₗ[R] X := { g11, Equiv.ofBijective g11 hg11 with }
  let x : Y →ₗ[R] X := a.symm.toLinearMap.comp g12
  let y : X →ₗ[R] Y := g21.comp a.symm.toLinearMap
  let b_lin : Y →ₗ[R] Y := g22 - y.comp (a.toLinearMap.comp x)
  have hmain : ∀ m n, g (m, n) = (a (m + x n), y (a (m + x n)) + b_lin n) := by
    intro m n
    have hsplit : (m, n) = LinearMap.inl R X Y m + LinearMap.inr R X Y n := by simp
    have hg1 : g (m, n) = (g11 m + g12 n, g21 m + g22 n) := by
      conv_lhs => rw [hsplit, map_add]
      rfl
    rw [hg1]
    ext
    · rw [map_add]
      change g11 m + g12 n = a m + a (a.symm (g12 n))
      rw [a.apply_symm_apply]
      rfl
    · rw [map_add, map_add]
      change g21 m + g22 n = (g21 (a.symm (a m)) + y (a (x n))) + (g22 n - y (a (x n)))
      rw [a.symm_apply_apply]
      abel
  have hb_bij : Function.Bijective b_lin := by
    constructor
    · intro n₁ n₂ hn
      have h1 : g (-x n₁, n₁) = (0, b_lin n₁) := by
        rw [hmain]; simp
      have h2 : g (-x n₂, n₂) = (0, b_lin n₂) := by
        rw [hmain]; simp
      have heq : g (-x n₁, n₁) = g (-x n₂, n₂) := by rw [h1, h2, hn]
      exact congrArg Prod.snd (g.injective heq)
    · intro n'
      obtain ⟨⟨m, n⟩, hmn⟩ := g.surjective (0, n')
      rw [hmain] at hmn
      have hm0 : a (m + x n) = 0 := congrArg Prod.fst hmn
      have hn' : y (a (m + x n)) + b_lin n = n' := congrArg Prod.snd hmn
      rw [hm0, map_zero, zero_add] at hn'
      exact ⟨n, hn'⟩
  let b : Y ≃ₗ[R] Y := { b_lin, Equiv.ofBijective b_lin hb_bij with }
  refine ⟨a, b, x, y, ?_⟩
  ext ⟨m, n⟩
  · exact congrArg Prod.fst (hmain m n)
  · exact congrArg Prod.snd (hmain m n)

lemma ldu_unique {a₁ a₂ : X ≃ₗ[R] X} {b₁ b₂ : Y ≃ₗ[R] Y}
    {x₁ x₂ : Y →ₗ[R] X} {y₁ y₂ : X →ₗ[R] Y}
    (h : lowerShear y₁ * diagEquiv a₁ b₁ * upperShear x₁ =
      lowerShear y₂ * diagEquiv a₂ b₂ * upperShear x₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have hfn : ∀ m n, (a₁ (m + x₁ n), y₁ (a₁ (m + x₁ n)) + b₁ n) =
      (a₂ (m + x₂ n), y₂ (a₂ (m + x₂ n)) + b₂ n) := fun m n => by
    have := LinearEquiv.congr_fun h (m, n)
    simpa [ldu_apply] using this
  have ha : a₁ = a₂ := by
    ext m
    have := congrArg Prod.fst (hfn m 0)
    simpa using this
  subst ha
  have hx : x₁ = x₂ := by
    ext n
    have := congrArg Prod.fst (hfn 0 n)
    simp only [zero_add] at this
    exact a₁.injective this
  subst hx
  have hy : y₁ = y₂ := by
    ext m
    obtain ⟨m', rfl⟩ := a₁.surjective m
    have := congrArg Prod.snd (hfn m' 0)
    simpa using this
  subst hy
  have hb : b₁ = b₂ := by
    ext n
    have := congrArg Prod.snd (hfn 0 n)
    simpa using add_left_cancel this
  exact ⟨rfl, hb, rfl, rfl⟩

@[simp]
lemma coordinates_one : coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) 0 0 = 1 := rfl

@[simp]
lemma coordinates_mul (a₁ a₂ : X ≃ₗ[R] X) (b₁ b₂ : Y ≃ₗ[R] Y)
    (x₁ x₂ : Y →ₗ[R] X) (y₁ y₂ : X →ₗ[R] Y) :
    coordinates a₁ b₁ x₁ y₁ * coordinates a₂ b₂ x₂ y₂ =
      coordinates (a₁ * a₂) (b₁ * b₂) (x₁ + x₂) (y₁ + y₂) := rfl

@[simp]
lemma coordinates_inv (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    (coordinates a b x y)⁻¹ = coordinates a⁻¹ b⁻¹ (-x) (-y) := rfl

lemma part4 (hsep : Separated R X Y) :
    ∃ e : Abelianization ((X × Y) ≃ₗ[R] (X × Y)) ≃*
      Abelianization (Blocks R X Y) ⧸ relations R X Y,
    ∀ g : (X × Y) ≃ₗ[R] (X × Y),
      ∃ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y),
       (∀ m n, g (m,n) = (a (m + x n), y (a (m + x n)) + b n)) ∧
        e (Abelianization.of g) =
          QuotientGroup.mk' (relations R X Y) (Abelianization.of (coordinates a b x y)) ∧
        (g ∈ commutator ((X × Y) ≃ₗ[R] (X × Y)) ↔
          Abelianization.of (coordinates a b x y) ∈ relations R X Y) := by
  let qmk := QuotientGroup.mk' (relations R X Y)
  have hrel_upper : ∀ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X),
      qmk (Abelianization.of (coordinates 1 1 (act a b x) 0)) =
        qmk (Abelianization.of (coordinates 1 1 x 0)) := by
    intro a b x
    have hr : Abelianization.of (coordinates 1 1 (act a b x - x) 0) ∈ relations R X Y :=
      Subgroup.subset_closure (Relation.upper a b x)
    have hq : qmk (Abelianization.of (coordinates 1 1 (act a b x - x) 0)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hr
    have hmul : coordinates 1 1 (act a b x) 0 =
        coordinates 1 1 (act a b x - x) 0 * coordinates 1 1 x 0 := by
      simp [sub_add_cancel]
    rw [hmul, map_mul, map_mul, hq, one_mul]
  have hrel_lower : ∀ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y),
      qmk (Abelianization.of (coordinates 1 1 0 (act b a y))) =
        qmk (Abelianization.of (coordinates 1 1 0 y)) := by
    intro a b y
    have hr : Abelianization.of (coordinates 1 1 0 (act b a y - y)) ∈ relations R X Y :=
      Subgroup.subset_closure (Relation.lower a b y)
    have hq : qmk (Abelianization.of (coordinates 1 1 0 (act b a y - y))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hr
    have hmul : coordinates 1 1 0 (act b a y) =
        coordinates 1 1 0 (act b a y - y) * coordinates 1 1 0 y := by
      simp [sub_add_cancel]
    rw [hmul, map_mul, map_mul, hq, one_mul]
  have hrel_transfer : ∀ (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y),
      (∀ m, a m = m + x (y m)) → (∀ n, b n = n + y (x n)) →
      qmk (Abelianization.of (coordinates a b⁻¹ 0 0)) = 1 := by
    intro x y a b ha hb
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Relation.transfer x y a b ha hb))
  have hldu : ∀ g : (X × Y) ≃ₗ[R] (X × Y),
      ∃ c : Blocks R X Y, ∃ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y),
        c = coordinates a b x y ∧ g = lowerShear y * diagEquiv a b * upperShear x := by
    intro g
    obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
    exact ⟨coordinates a b x y, a, b, x, y, rfl, hg⟩
  let coordOf (g : (X × Y) ≃ₗ[R] (X × Y)) : Blocks R X Y := Classical.choose (hldu g)
  have hcoordOf : ∀ (g : (X × Y) ≃ₗ[R] (X × Y)) (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y)
      (x : Y →ₗ[R] X) (y : X →ₗ[R] Y),
      g = lowerShear y * diagEquiv a b * upperShear x → coordOf g = coordinates a b x y := by
    intro g a b x y hg
    obtain ⟨a', b', x', y', hc, hg'⟩ := Classical.choose_spec (hldu g)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ldu_unique (hg'.symm.trans hg)
    exact hc
  let fwdFun (g : (X × Y) ≃ₗ[R] (X × Y)) : Abelianization (Blocks R X Y) ⧸ relations R X Y :=
    qmk (Abelianization.of (coordOf g))
  have hfwd_lower : ∀ (y₀ : X →ₗ[R] Y) (g : (X × Y) ≃ₗ[R] (X × Y)),
      fwdFun (lowerShear y₀ * g) = qmk (Abelianization.of (coordinates 1 1 0 y₀)) * fwdFun g := by
    intro y₀ g
    obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
    have hmul : lowerShear y₀ * g = lowerShear (y₀ + y) * diagEquiv a b * upperShear x := by
      rw [hg, lowerShear_add]
      ac_rfl
    dsimp [fwdFun]
    rw [hcoordOf _ _ _ _ _ hmul, hcoordOf _ _ _ _ _ hg]
    have hc : coordinates a b x (y₀ + y) = coordinates 1 1 0 y₀ * coordinates a b x y := by simp
    rw [hc, map_mul, map_mul]
  have hfwd_diag : ∀ (a₀ : X ≃ₗ[R] X) (b₀ : Y ≃ₗ[R] Y) (g : (X × Y) ≃ₗ[R] (X × Y)),
      fwdFun (diagEquiv a₀ b₀ * g) = qmk (Abelianization.of (coordinates a₀ b₀ 0 0)) * fwdFun g := by
    intro a₀ b₀ g
    obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
    have hmul : diagEquiv a₀ b₀ * g =
        lowerShear (act b₀ a₀ y) * diagEquiv (a₀ * a) (b₀ * b) * upperShear x := by
      rw [hg, ← mul_assoc, ← mul_assoc, diagEquiv_mul_lowerShear, mul_assoc (lowerShear _),
        ← diagEquiv_mul]
    dsimp [fwdFun]
    rw [hcoordOf _ _ _ _ _ hmul, hcoordOf _ _ _ _ _ hg]
    have hc1 : coordinates (a₀ * a) (b₀ * b) x (act b₀ a₀ y) =
        coordinates a₀ b₀ 0 0 * coordinates 1 1 0 (act b₀ a₀ y) * coordinates a b x 0 := by
      simp
    have hc2 : coordinates a b x y = coordinates 1 1 0 y * coordinates a b x 0 := by
      simp
    rw [hc1, hc2, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hrel_lower a₀ b₀ y]
    simp only [← map_mul]
    congr 1
    ac_rfl
  have hfwd_upper : ∀ (x₀ : Y →ₗ[R] X) (g : (X × Y) ≃ₗ[R] (X × Y)),
      fwdFun (upperShear x₀ * g) = qmk (Abelianization.of (coordinates 1 1 x₀ 0)) * fwdFun g := by
    intro x₀ g
    obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
    let a₁_lin : X →ₗ[R] X := LinearMap.id + x₀.comp y
    let a₁ : X ≃ₗ[R] X := { a₁_lin, Equiv.ofBijective a₁_lin (hsep x₀ y) with }
    let b₁_lin : Y →ₗ[R] Y := LinearMap.id + y.comp x₀
    let b₁ : Y ≃ₗ[R] Y := { b₁_lin, Equiv.ofBijective b₁_lin (separated_symm hsep y x₀) with }
    have ha₁ : ∀ m, a₁ m = m + x₀ (y m) := fun _ => rfl
    have hb₁ : ∀ n, b₁ n = n + y (x₀ n) := fun _ => rfl
    have htr := ldu_transfer_eq x₀ y a₁ b₁ ha₁ hb₁
    have hmul : upperShear x₀ * g =
        lowerShear (y.comp a₁.symm.toLinearMap) * diagEquiv (a₁ * a) (b₁⁻¹ * b) *
          upperShear (act a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀) + x) := by
      calc upperShear x₀ * g
          = (upperShear x₀ * lowerShear y) * diagEquiv a b * upperShear x := by rw [hg]; ac_rfl
        _ = (lowerShear (y.comp a₁.symm.toLinearMap) * diagEquiv a₁ b₁⁻¹ *
              upperShear (a₁.symm.toLinearMap.comp x₀)) * diagEquiv a b * upperShear x := by
            rw [htr]
        _ = lowerShear (y.comp a₁.symm.toLinearMap) * diagEquiv a₁ b₁⁻¹ *
              (upperShear (a₁.symm.toLinearMap.comp x₀) * diagEquiv a b) * upperShear x := by
            ac_rfl
        _ = lowerShear (y.comp a₁.symm.toLinearMap) * (diagEquiv a₁ b₁⁻¹ * diagEquiv a b) *
              (upperShear (act a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀)) * upperShear x) := by
            rw [upperShear_mul_diagEquiv]; ac_rfl
        _ = lowerShear (y.comp a₁.symm.toLinearMap) * diagEquiv (a₁ * a) (b₁⁻¹ * b) *
              upperShear (act a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀) + x) := by
            rw [← diagEquiv_mul, ← upperShear_add]
    dsimp [fwdFun]
    rw [hcoordOf _ _ _ _ _ hmul, hcoordOf _ _ _ _ _ hg]
    have hsplit1 : coordinates (a₁ * a) (b₁⁻¹ * b)
        (act a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀) + x) (y.comp a₁.symm.toLinearMap) =
        coordinates a₁ b₁⁻¹ 0 0 *
          coordinates 1 1 (act a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀)) 0 *
          coordinates 1 1 0 (act 1 a₁ y) *
          coordinates a b x 0 := by
      ext <;> simp [act]
    have hsplit2 : coordinates a b x y = coordinates 1 1 0 y * coordinates a b x 0 := by simp
    rw [hsplit1, hsplit2]
    simp only [map_mul, hrel_transfer x₀ y a₁ b₁ ha₁ hb₁, one_mul,
      hrel_upper a⁻¹ b⁻¹ (a₁.symm.toLinearMap.comp x₀)]
    rw [hrel_lower a₁ 1 y]
    have hact_a1 : a₁.symm.toLinearMap.comp x₀ = act a₁⁻¹ 1 x₀ := by
      ext n; rfl
    rw [hact_a1, hrel_upper a₁⁻¹ 1 x₀]
    simp only [← map_mul]
    congr 1
    ac_rfl
  let fwd₀ : ((X × Y) ≃ₗ[R] (X × Y)) →* Abelianization (Blocks R X Y) ⧸ relations R X Y :=
    { toFun := fwdFun
      map_one' := by
        dsimp [fwdFun]
        have h1 : (1 : (X × Y) ≃ₗ[R] (X × Y)) =
            lowerShear (0 : X →ₗ[R] Y) * diagEquiv 1 1 * upperShear (0 : Y →ₗ[R] X) := by
          simp
        rw [hcoordOf _ _ _ _ _ h1]
        simp
      map_mul' := fun g₁ g₂ => by
        obtain ⟨a₁, b₁, x₁, y₁, hg₁⟩ := ldu_exists hsep g₁
        calc fwdFun (g₁ * g₂)
            = fwdFun (lowerShear y₁ * (diagEquiv a₁ b₁ * (upperShear x₁ * g₂))) := by
              rw [hg₁]; ac_rfl
          _ = qmk (Abelianization.of (coordinates 1 1 0 y₁)) *
                (qmk (Abelianization.of (coordinates a₁ b₁ 0 0)) *
                (qmk (Abelianization.of (coordinates 1 1 x₁ 0)) * fwdFun g₂)) := by
              rw [hfwd_lower, hfwd_diag, hfwd_upper]
          _ = qmk (Abelianization.of (coordinates a₁ b₁ x₁ y₁)) * fwdFun g₂ := by
              have hc : coordinates a₁ b₁ x₁ y₁ =
                  coordinates 1 1 0 y₁ * (coordinates a₁ b₁ 0 0 * coordinates 1 1 x₁ 0) := by
                simp
              simp only [hc, map_mul, mul_assoc]
          _ = fwdFun g₁ * fwdFun g₂ := by
              dsimp [fwdFun]; rw [hcoordOf _ _ _ _ _ hg₁] }
  let fwd : Abelianization ((X × Y) ≃ₗ[R] (X × Y)) →*
      Abelianization (Blocks R X Y) ⧸ relations R X Y :=
    Abelianization.lift fwd₀
  let bwd₀ : Blocks R X Y →* Abelianization ((X × Y) ≃ₗ[R] (X × Y)) :=
    { toFun := fun p => Abelianization.of
        (lowerShear (Multiplicative.toAdd p.2.2) * diagEquiv p.1.1 p.1.2 *
          upperShear (Multiplicative.toAdd p.2.1))
      map_one' := by simp
      map_mul' := fun p q => by
        rcases p with ⟨⟨a₁, b₁⟩, ox₁, oy₁⟩
        rcases q with ⟨⟨a₂, b₂⟩, ox₂, oy₂⟩
        change Abelianization.of (lowerShear (oy₁.toAdd + oy₂.toAdd) *
            diagEquiv (a₁ * a₂) (b₁ * b₂) * upperShear (ox₁.toAdd + ox₂.toAdd)) =
          Abelianization.of (lowerShear oy₁.toAdd * diagEquiv a₁ b₁ * upperShear ox₁.toAdd) *
          Abelianization.of (lowerShear oy₂.toAdd * diagEquiv a₂ b₂ * upperShear ox₂.toAdd)
        rw [lowerShear_add, diagEquiv_mul, upperShear_add]
        simp only [map_mul]
        ac_rfl }
  let bwd₁ : Abelianization (Blocks R X Y) →* Abelianization ((X × Y) ≃ₗ[R] (X × Y)) :=
    Abelianization.lift bwd₀
  have hbwd_ker : relations R X Y ≤ bwd₁.ker := by
    rw [relations, Subgroup.closure_le]
    rintro z hz
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    cases hz with
    | upper a b x =>
      change bwd₀ (coordinates 1 1 (act a b x - x) 0) = 1
      dsimp [bwd₀, coordinates]
      simp only [diagEquiv_one, lowerShear_zero, one_mul, mul_one]
      rw [sub_eq_add_neg, upperShear_add, map_mul]
      have hconj : upperShear (act a b x) =
          diagEquiv a b * upperShear x * (diagEquiv a b)⁻¹ := by
        rw [diagEquiv_mul_upperShear]; group
      have hneg : upperShear (-x) = (upperShear x)⁻¹ := by
        apply mul_eq_one_iff_eq_inv.mp
        rw [← upperShear_add]
        simp
      rw [hconj, hneg, map_mul, map_mul, map_inv, map_inv]
      have hcomm : Abelianization.of (diagEquiv a b) * Abelianization.of (upperShear x) *
          (Abelianization.of (diagEquiv a b))⁻¹ * (Abelianization.of (upperShear x))⁻¹ =
          (Abelianization.of (diagEquiv a b) * (Abelianization.of (diagEquiv a b))⁻¹) *
            (Abelianization.of (upperShear x) * (Abelianization.of (upperShear x))⁻¹) := by ac_rfl
      rw [hcomm]
      simp
    | lower a b y =>
      change bwd₀ (coordinates 1 1 0 (act b a y - y)) = 1
      dsimp [bwd₀, coordinates]
      simp only [diagEquiv_one, upperShear_zero, mul_one]
      rw [sub_eq_add_neg, lowerShear_add, map_mul]
      have hconj : lowerShear (act b a y) =
          diagEquiv a b * lowerShear y * (diagEquiv a b)⁻¹ := by
        rw [diagEquiv_mul_lowerShear]; group
      have hneg : lowerShear (-y) = (lowerShear y)⁻¹ := by
        apply mul_eq_one_iff_eq_inv.mp
        rw [← lowerShear_add]
        simp
      rw [hconj, hneg, map_mul, map_mul, map_inv, map_inv]
      have hcomm : Abelianization.of (diagEquiv a b) * Abelianization.of (lowerShear y) *
          (Abelianization.of (diagEquiv a b))⁻¹ * (Abelianization.of (lowerShear y))⁻¹ =
          (Abelianization.of (diagEquiv a b) * (Abelianization.of (diagEquiv a b))⁻¹) *
            (Abelianization.of (lowerShear y) * (Abelianization.of (lowerShear y))⁻¹) := by ac_rfl
      rw [hcomm]
      simp
    | transfer x y a b ha hb =>
      change bwd₀ (coordinates a b⁻¹ 0 0) = 1
      dsimp [bwd₀, coordinates]
      simp only [upperShear_zero, lowerShear_zero, one_mul, mul_one]
      have htr := ldu_transfer_eq x y a b ha hb
      have h1 : Abelianization.of (upperShear x * lowerShear y) =
          Abelianization.of (lowerShear (y.comp a.symm.toLinearMap) * diagEquiv a b⁻¹ *
            upperShear (a.symm.toLinearMap.comp x)) := congrArg Abelianization.of htr
      have hl : lowerShear (y.comp a.symm.toLinearMap) =
          diagEquiv a 1 * lowerShear y * (diagEquiv a 1)⁻¹ := by
        have hact : act (1 : Y ≃ₗ[R] Y) a y = y.comp a.symm.toLinearMap := by
          ext m; simp [act]
        rw [← hact, diagEquiv_mul_lowerShear]; group
      have hu : upperShear (a.symm.toLinearMap.comp x) =
          diagEquiv a⁻¹ 1 * upperShear x * (diagEquiv a⁻¹ 1)⁻¹ := by
        have hact : act a⁻¹ (1 : Y ≃ₗ[R] Y) x = a.symm.toLinearMap.comp x := by
          ext n; rfl
        rw [← hact, diagEquiv_mul_upperShear]; group
      simp only [map_mul, hl, hu, map_inv] at h1
      have hl' : Abelianization.of (diagEquiv a 1) * Abelianization.of (lowerShear y) *
          (Abelianization.of (diagEquiv a 1))⁻¹ = Abelianization.of (lowerShear y) := by
        rw [mul_right_comm, mul_inv_cancel, one_mul]
      have hu' : Abelianization.of (diagEquiv a⁻¹ 1) * Abelianization.of (upperShear x) *
          (Abelianization.of (diagEquiv a⁻¹ 1))⁻¹ = Abelianization.of (upperShear x) := by
        rw [mul_right_comm, mul_inv_cancel, one_mul]
      rw [hl', hu'] at h1
      have h1' : Abelianization.of (upperShear x) * Abelianization.of (lowerShear y) =
          Abelianization.of (upperShear x) * Abelianization.of (lowerShear y) *
            Abelianization.of (diagEquiv a b⁻¹) := by
        simpa [mul_left_comm, mul_comm] using h1
      exact (mul_left_cancel (a := Abelianization.of (upperShear x) * Abelianization.of (lowerShear y))
        (by simpa using h1')).symm
  let bwd : Abelianization (Blocks R X Y) ⧸ relations R X Y →*
      Abelianization ((X × Y) ≃ₗ[R] (X × Y)) :=
    QuotientGroup.lift (relations R X Y) bwd₁ hbwd_ker
  let e : Abelianization ((X × Y) ≃ₗ[R] (X × Y)) ≃*
      Abelianization (Blocks R X Y) ⧸ relations R X Y :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => by
        induction z using QuotientGroup.induction_on with
        | H g =>
          obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
          change bwd (fwd (Abelianization.of g)) = Abelianization.of g
          change bwd (fwd₀ g) = Abelianization.of g
          dsimp [fwd₀, fwdFun]
          rw [hcoordOf g a b x y hg]
          change bwd₁ (Abelianization.of (coordinates a b x y)) = Abelianization.of g
          change bwd₀ (coordinates a b x y) = Abelianization.of g
          dsimp [bwd₀, coordinates]
          simp only [← hg]
      right_inv := fun z => by
        induction z using QuotientGroup.induction_on with
        | H w =>
          induction w using QuotientGroup.induction_on with
          | H p =>
            rcases p with ⟨⟨a, b⟩, ox, oy⟩
            change fwd (bwd (qmk (Abelianization.of ((a, b), ox, oy)))) =
              qmk (Abelianization.of ((a, b), ox, oy))
            change fwd (bwd₀ ((a, b), ox, oy)) = qmk (Abelianization.of ((a, b), ox, oy))
            dsimp [bwd₀, fwd, fwd₀, fwdFun]
            rw [hcoordOf _ a b ox.toAdd oy.toAdd rfl]
            rfl
      map_mul' := fwd.map_mul }
  refine ⟨e, fun g => ?_⟩
  obtain ⟨a, b, x, y, hg⟩ := ldu_exists hsep g
  refine ⟨a, b, x, y, fun m n => ?_, ?_, ?_⟩
  · have := LinearEquiv.congr_fun hg (m, n)
    simpa [ldu_apply] using this
  · change fwd₀ g = qmk (Abelianization.of (coordinates a b x y))
    dsimp [fwd₀, fwdFun]
    rw [hcoordOf g a b x y hg]
  · have he_of : e (Abelianization.of g) = qmk (Abelianization.of (coordinates a b x y)) := by
      change fwd₀ g = qmk (Abelianization.of (coordinates a b x y))
      dsimp [fwd₀, fwdFun]
      rw [hcoordOf g a b x y hg]
    rw [← Abelianization.ker_of ((X × Y) ≃ₗ[R] (X × Y)), MonoidHom.mem_ker,
      ← e.map_eq_one_iff, he_of]
    simp [qmk, QuotientGroup.eq_one_iff]

lemma mem_relations_upper_iff (x : Y →ₗ[R] X) :
    Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) x 0) ∈ relations R X Y ↔
      x ∈ differences R X Y := by
  constructor
  · intro hx
    let qmkA := QuotientAddGroup.mk' (differences R X Y)
    let ψ₀ : Blocks R X Y →* Multiplicative ((Y →ₗ[R] X) ⧸ differences R X Y) :=
      { toFun := fun p => Multiplicative.ofAdd (qmkA p.2.1.toAdd)
        map_one' := rfl
        map_mul' := fun p q => by
          change Multiplicative.ofAdd (qmkA (p.2.1 * q.2.1).toAdd) =
            Multiplicative.ofAdd (qmkA p.2.1.toAdd) * Multiplicative.ofAdd (qmkA q.2.1.toAdd)
          rw [toAdd_mul, map_add, ofAdd_add] }
    let ψ₁ : Abelianization (Blocks R X Y) →* Multiplicative ((Y →ₗ[R] X) ⧸ differences R X Y) :=
      Abelianization.lift ψ₀
    have hker : relations R X Y ≤ ψ₁.ker := by
      rw [relations, Subgroup.closure_le]
      rintro z hz
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      cases hz with
      | upper a b x₀ =>
        have hmem : act a b x₀ - x₀ ∈ differences R X Y :=
          AddSubgroup.subset_closure ⟨a, b, x₀, rfl⟩
        have h0 : qmkA (act a b x₀ - x₀) = 0 := by
          change QuotientAddGroup.mk' (differences R X Y) (act a b x₀ - x₀) = 0
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
          exact hmem
        change Multiplicative.ofAdd (qmkA (act a b x₀ - x₀)) = 1
        rw [h0, ofAdd_zero]
      | lower a b y₀ =>
        change Multiplicative.ofAdd (qmkA (0 : Y →ₗ[R] X)) = 1
        simp [qmkA]
      | transfer x₀ y₀ a b ha hb =>
        change Multiplicative.ofAdd (qmkA (0 : Y →ₗ[R] X)) = 1
        simp [qmkA]
    have h1 : ψ₁ (Abelianization.of (coordinates 1 1 x 0)) = 1 := hker hx
    change Multiplicative.ofAdd (qmkA x) = 1 at h1
    change Multiplicative.ofAdd (QuotientAddGroup.mk' (differences R X Y) x) = 1 at h1
    rw [ofAdd_eq_one, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h1
    exact h1
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨a, b, x₀, rfl⟩
      exact Subgroup.subset_closure (Relation.upper a b x₀)
    | zero =>
      simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      have hmul : coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) (x₁ + x₂) 0 =
          coordinates 1 1 x₁ 0 * coordinates 1 1 x₂ 0 := by simp
      rw [hmul, map_mul]
      exact Subgroup.mul_mem _ ih₁ ih₂
    | neg x₀ _ ih =>
      have hinv : coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) (-x₀) 0 =
          (coordinates 1 1 x₀ 0)⁻¹ := by simp
      rw [hinv, map_inv]
      exact Subgroup.inv_mem _ ih

lemma part2 (hsep : Separated R X Y) (x : Y →ₗ[R] X) (g : (X × Y) ≃ₗ[R] (X × Y))
    (hg : ∀ m n, g (m, n) = (m + x n, n)) :
    g ∈ commutator ((X × Y) ≃ₗ[R] (X × Y)) ↔ x ∈ differences R X Y := by
  obtain ⟨_, hpart4⟩ := part4 hsep
  obtain ⟨a, b, x', y', hmn, _, hcomm⟩ := hpart4 g
  have heq : lowerShear y' * diagEquiv a b * upperShear x' =
      lowerShear (0 : X →ₗ[R] Y) * diagEquiv 1 1 * upperShear x := by
    ext ⟨m, n⟩
    · have := congrArg Prod.fst (hmn m n)
      have := this.symm.trans (congrArg Prod.fst (hg m n))
      simpa [ldu_apply] using this
    · have := congrArg Prod.snd (hmn m n)
      have := this.symm.trans (congrArg Prod.snd (hg m n))
      simpa [ldu_apply] using this
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ldu_unique heq
  exact hcomm.trans (mem_relations_upper_iff x')

end Helpers

end OMA.P_mo_154628

theorem OMA.solution : type_of% @OMA.S_mo_154628.main := by
  intro R X Y _ _ _ _ _
  exact ⟨OMA.P_mo_154628.part1, OMA.P_mo_154628.part2, OMA.P_mo_154628.part3, OMA.P_mo_154628.part4⟩
