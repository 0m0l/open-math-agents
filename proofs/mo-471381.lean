import OMAStatements.S_mo_471381

open CategoryTheory OMA.S_mo_471381

namespace OMA.P_mo_471381

def collapse (x : Fin 4) : Fin 3 :=
  if x = 0 then 0 else if x = 3 then 2 else 1

lemma monoCollapse : Monotone collapse := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | exact (by decide) | contradiction

def q : Fin 4 ⥤ Fin 3 := monoCollapse.functor

lemma cartLift : ∀ (y : Fin 4) (a : Fin 3), a ≤ collapse y →
    ∃ x : Fin 4, collapse x = a ∧ x ≤ y ∧
      ∀ z : Fin 4, z ≤ y → collapse z ≤ collapse x → z ≤ x := by decide

lemma cocartLift : ∀ (x : Fin 4) (b : Fin 3), collapse x ≤ b →
    ∃ y : Fin 4, collapse y = b ∧ x ≤ y ∧
      ∀ z : Fin 4, x ≤ z → collapse y ≤ collapse z → y ≤ z := by decide

lemma cartId {X Y : Fin 3} (f : X ⟶ Y) : IsCartesian (𝟭 (Fin 3)) f := by
  intro Z g u h
  exact ⟨u, ⟨rfl, Subsingleton.elim _ _⟩, fun k _ => Subsingleton.elim _ _⟩

lemma cocartId {X Y : Fin 3} (f : X ⟶ Y) : IsCocartesian (𝟭 (Fin 3)) f := by
  intro Z g u h
  exact ⟨u, ⟨rfl, Subsingleton.elim _ _⟩, fun k _ => Subsingleton.elim _ _⟩

lemma idBifib : IsBifibration (𝟭 (Fin 3)) := by
  constructor
  · intro Y a u
    exact ⟨a, rfl, u, cartId u, Subsingleton.elim _ _⟩
  · intro X b u
    exact ⟨b, rfl, u, cocartId u, Subsingleton.elim _ _⟩

lemma qBifib : IsBifibration q := by
  constructor
  · intro Y a u
    obtain ⟨x, hx, hxy, hmax⟩ := cartLift Y a (leOfHom u)
    refine ⟨x, hx, homOfLE hxy, ?_, Subsingleton.elim _ _⟩
    intro Z g v h
    exact ⟨homOfLE (hmax Z (leOfHom g) (leOfHom v)),
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun k _ => Subsingleton.elim _ _⟩
  · intro X b u
    obtain ⟨y, hy, hxy, hmin⟩ := cocartLift X b (leOfHom u)
    refine ⟨y, hy, homOfLE hxy, ?_, Subsingleton.elim _ _⟩
    intro Z g v h
    exact ⟨homOfLE (hmin Z (leOfHom g) (leOfHom v)),
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun k _ => Subsingleton.elim _ _⟩

def c3 : Fin 3 ⥤ Fin 3 :=
  (show Monotone (fun _ : Fin 3 => (0 : Fin 3)) from fun _ _ _ => le_rfl).functor

def c4 : Fin 3 ⥤ Fin 4 :=
  (show Monotone (fun _ : Fin 3 => (0 : Fin 4)) from fun _ _ _ => le_rfl).functor

def H : BiFibHom (𝟭 (Fin 3)) q where
  u := c3
  F := c4
  comm := rfl
  presCart := by
    intro X Y f hf Z g u h
    exact ⟨g, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun k _ => Subsingleton.elim _ _⟩
  presCocart := by
    intro X Y f hf Z g u h
    exact ⟨g, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun k _ => Subsingleton.elim _ _⟩

def tau : H.u ⟶ 𝟭 (Fin 3) where
  app x := homOfLE (Fin.zero_le x)
  naturality _ _ _ := Subsingleton.elim _ _

lemma zeroFiber : ∀ x : Fin 4, collapse x = 0 → x = 0 := by decide

lemma twoFiber : ∀ x : Fin 4, collapse x = 2 → x = 3 := by decide

lemma noSection (K : BiFibHom (𝟭 (Fin 3)) q) (hk : K.u = 𝟭 (Fin 3)) : False := by
  have he (x : Fin 3) : collapse (K.F.obj x) = x := by
    have h := Functor.congr_obj K.comm x
    rw [hk] at h
    exact h
  have h0 := zeroFiber _ (he 0)
  have h2 := twoFiber _ (he 2)
  have hc := K.presCocart (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (cocartId _)
  have ha := K.presCart (homOfLE (by decide : (1 : Fin 3) ≤ 2)) (cartId _)
  have g : K.F.obj 0 ⟶ (1 : Fin 4) := homOfLE (by rw [h0]; decide)
  have u : q.obj (K.F.obj 1) ⟶ q.obj (1 : Fin 4) :=
    homOfLE (by change collapse (K.F.obj 1) ≤ collapse 1; rw [he]; decide)
  obtain ⟨l, _⟩ := hc 1 g u (Subsingleton.elim _ _)
  have g' : (2 : Fin 4) ⟶ K.F.obj 2 := homOfLE (by rw [h2]; decide)
  have u' : q.obj (2 : Fin 4) ⟶ q.obj (K.F.obj 1) :=
    homOfLE (by change collapse 2 ≤ collapse (K.F.obj 1); rw [he]; decide)
  obtain ⟨r, _⟩ := ha 2 g' u' (Subsingleton.elim _ _)
  exact (by decide : ¬ (2 : Fin 4) ≤ 1) (le_trans (leOfHom r) (leOfHom l))

end OMA.P_mo_471381

open OMA.P_mo_471381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471381.main) := by
  intro h
  have hop := (h (Fin 3) (Fin 3) (Fin 4) (Fin 3) (𝟭 _) q idBifib qBifib).2
  obtain ⟨K, hk, _⟩ := hop H (𝟭 (Fin 3)) tau
  exact noSection K hk
