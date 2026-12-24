import OMAStatements.S_mo_447346
import Mathlib

-- Problem: mo-447346
-- Upstream: https://mathoverflow.net/questions/447346
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_447346
open OMA.S_mo_447346
variable {A B C : AbGrp}

lemma restore (x y : A.Carrier) :
    A.add (A.add (A.neg x) y) x = y := by
  rw [A.add_assoc, A.add_comm y, ← A.add_assoc, A.neg_add_cancel, A.zero_add]

lemma injKer (f : AbHom A B)
    (h : ∀ x, f.toFun x = B.zero → x = A.zero) : IsAbInj f := by
  intro x y e
  have t := h (A.add (A.neg x) y) (by
    rw [f.map_add, f.map_neg, e, B.neg_add_cancel])
  have u := restore (A := A) x y
  rwa [t, A.zero_add] at u

lemma five (L R : HomotopyLES) (m : LESMorphism L R)
    (hf : ∀ k, IsAbIso (m.fF k)) (he : ∀ k, IsAbIso (m.fE k)) :
    ∀ k, 1 ≤ k → IsAbIso (m.fB k) := by
  rintro (_|k) hk
  · omega
  constructor
  · apply injKer
    intro x hx
    have d := m.comm_bdry k x
    rw [hx, (R.bdry k).map_zero] at d
    obtain ⟨y, rfl⟩ := (L.exact_B k x).mp
      ((hf k).1 _ _ (d.symm.trans (m.fF k).map_zero.symm))
    obtain ⟨z, hz⟩ := (R.exact_E _ _).mp ((m.comm_p _ y).trans hx)
    obtain ⟨w, rfl⟩ := (hf _).2 z
    rw [← (he _).1 _ _ ((m.comm_i _ w).symm.trans hz)]
    exact (L.exact_E _ _).mpr ⟨w, rfl⟩
  · intro x
    obtain ⟨y, hy⟩ := (hf k).2 ((R.bdry k).toFun x)
    have t : (L.i k).toFun y = (L.E k).zero := by
      apply (he k).1
      rw [← m.comm_i, hy, (m.fE k).map_zero]
      exact (R.exact_F k _).mpr ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (L.exact_F k y).mp t
    let a := (m.fB (k+1)).toFun z
    obtain ⟨w, hw⟩ := (R.exact_B k ((R.B (k+1)).add ((R.B (k+1)).neg a) x)).mp
      (by dsimp [a]; rw [(R.bdry k).map_add, (R.bdry k).map_neg, m.comm_bdry,
        hy, (R.F k).neg_add_cancel])
    obtain ⟨v, rfl⟩ := (he _).2 w
    refine ⟨(L.B (k+1)).add ((L.p _).toFun v) z, ?_⟩
    rw [(m.fB _).map_add, ← m.comm_p, hw]
    exact restore (A := R.B (k+1)) a x

def comp (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_neg x := by rw [f.map_neg, g.map_neg]

lemma transfer (f : AbHom A B) (hf : IsAbIso f) (h : AbIso A C) : AbIso B C := by
  obtain ⟨g, hg⟩ := h
  choose r hr using hf.2
  have left (a) : r (f.toFun a) = a := hf.1 _ _ (hr _)
  let s : AbHom B A := {
    toFun := r
    map_zero := hf.1 _ _ ((hr _).trans f.map_zero.symm)
    map_add := fun x y => hf.1 _ _ (by rw [hr, f.map_add, hr, hr])
    map_neg := fun x => hf.1 _ _ (by rw [hr, f.map_neg, hr]) }
  refine ⟨comp g s, ?_, ?_⟩
  · intro x y e
    have eq : r x = r y := hg.1 _ _ e
    exact (hr x).symm.trans ((congrArg f.toFun eq).trans (hr y))
  · intro z
    obtain ⟨a, rfl⟩ := hg.2 z
    exact ⟨f.toFun a, congrArg g.toFun (left a)⟩

lemma evenKernel (u : AbHom A ZGrp) (hu : IsAbIso u)
    (v : AbHom A Z2Grp) (hv : IsAbSurj v) (x : A.Carrier) :
    v.toFun x = Z2Grp.zero ↔ ∃ n : ℤ, u.toFun x = n + n := by
  have dbl (y : A.Carrier) : (∃ n : ℤ, u.toFun y = n + n) → v.toFun y = Z2Grp.zero := by
    rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := hu.2 n
    have e : y = A.add a a := hu.1 _ _ (by rw [u.map_add, ha]; exact hn)
    rw [e, v.map_add]
    change xor (v.toFun a) (v.toFun a) = false
    cases v.toFun a <;> rfl
  refine ⟨fun hx => ?_, dbl x⟩
  obtain ⟨y, hy⟩ := hv true
  have parity (a : ℤ) (h : a % 2 ≠ 1) : ∃ n : ℤ, a = n + n := ⟨a / 2, by omega⟩
  have diff (a b : ℤ) (h : b % 2 = 1) (t : (a + b) % 2 = 1) : ∃ n : ℤ, a = n + n := ⟨a / 2, by omega⟩
  have odd (z : A.Carrier) (hz : v.toFun z = true) : Int.emod (u.toFun z) 2 = 1 := by
    by_contra h
    have e := dbl z (parity _ h)
    rw [hz] at e
    contradiction
  have h₁ := odd y hy
  have h₂ := odd (A.add x y) (by rw [v.map_add, hx, Z2Grp.zero_add, hy])
  rw [u.map_add] at h₂
  exact diff (u.toFun x) (u.toFun y) h₁ h₂

lemma first (L : HomotopyLES) (h : IsAbZero (L.E 1))
    (hf : AbIso (L.F 0) ZGrp) (he : AbIso (L.E 0) Z2Grp)
    (hs : IsAbSurj (L.i 0)) : AbIso (L.B 1) ZGrp := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := he
  have hv : IsAbSurj (comp w (L.i 0)) := by
    intro b
    obtain ⟨a, rfl⟩ := hw.2 b
    obtain ⟨c, rfl⟩ := hs a
    exact ⟨c, rfl⟩
  let f := comp u (L.bdry 0)
  have even (x : (L.B 1).Carrier) : ∃ n : ℤ, f.toFun x = n + n := by
    apply (evenKernel u hu _ hv ((L.bdry 0).toFun x)).mp
    exact (congrArg w.toFun ((L.exact_F 0 _).mpr ⟨x, rfl⟩)).trans w.map_zero
  choose r hr using even
  have ra (x y) : r ((L.B 1).add x y) = r x + r y := by
    have e := f.map_add x y
    rw [hr, hr, hr] at e
    have aux (a b c : ℤ) (t : a + a = (b + b) + (c + c)) : a = b + c := by omega
    exact aux _ _ _ e
  have rz : r (L.B 1).zero = 0 := by
    have e := ra (L.B 1).zero (L.B 1).zero
    rw [(L.B 1).zero_add] at e
    omega
  have rn (x) : r ((L.B 1).neg x) = -r x := by
    have e := ra ((L.B 1).neg x) x
    rw [(L.B 1).neg_add_cancel, rz] at e
    omega
  refine ⟨⟨r, rz, ra, rn⟩, ?_, ?_⟩
  · have hi : IsAbInj (L.bdry 0) := by
      apply injKer
      intro x hx
      obtain ⟨a, rfl⟩ := (L.exact_B 0 x).mp hx
      rw [h a, (L.p 1).map_zero]
    intro x y e
    change r x = r y at e
    apply hi
    apply hu.1
    change f.toFun x = f.toFun y
    rw [hr, hr, e]
  · intro n
    change ℤ at n
    obtain ⟨a, ha⟩ := hu.2 (n + n)
    have t := (evenKernel u hu _ hv a).mpr ⟨n, ha⟩
    obtain ⟨x, rfl⟩ := (L.exact_F 0 a).mp (hw.1 _ _ (t.trans w.map_zero.symm))
    change f.toFun x = n + n at ha
    rw [hr] at ha
    change @Eq ℤ (r x + r x) (n + n) at ha
    exact ⟨x, show r x = n by omega⟩

lemma nonzero (h : AbIso A ZGrp) : ¬ IsAbZero A := by
  rintro hz
  obtain ⟨f, hf⟩ := h
  obtain ⟨x, hx⟩ := hf.2 (1 : ℤ)
  rw [hz x, f.map_zero] at hx
  exact (by decide : (0 : ℤ) ≠ 1) hx

def ident (G : AbGrp) : AbHom G G :=
  ⟨id, rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma identIso (G : AbGrp) : IsAbIso (ident G) :=
  ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩

def trivialGrp : AbGrp :=
  ⟨Unit, (), fun _ _ => (), id, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

def nullHom (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add _).symm
  map_neg _ := by
    have e := H.neg_add_cancel H.zero
    rw [H.add_comm, H.zero_add] at e
    exact e.symm

def model (G : AbGrp) : HomotopyLES where
  F _ := trivialGrp
  E k := Nat.casesOn (motive := fun _ => AbGrp) k trivialGrp (fun _ => G)
  B k := Nat.casesOn (motive := fun _ => AbGrp) k trivialGrp (fun _ => G)
  B0_zero _ := rfl
  i _ := nullHom _ _
  p _ := ident _
  bdry _ := nullHom _ _
  exact_E _ _ := ⟨fun e => ⟨(), e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
  exact_B _ x := ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  exact_F _ _ := ⟨fun _ => ⟨G.zero, rfl⟩, fun _ => rfl⟩

def same (L : HomotopyLES) : LESMorphism L L :=
  ⟨fun _ => ident _, fun _ => ident _, fun _ => ident _,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end OMA.Aux_mo_447346

open OMA.S_mo_447346 OMA.Aux_mo_447346

theorem OMA.solution : type_of% @OMA.S_mo_447346.main := by
  refine ⟨⟨?_, five⟩, ?_, ?_, ?_, ?_⟩
  · intro A B s r h
    have hi : IsAbInj s := by
      intro x y e
      exact (h x).symm.trans ((congrArg r.toFun e).trans (h y))
    exact ⟨hi, fun x => ⟨_, h x⟩, fun t => t.2, fun t => ⟨hi, t⟩⟩
  · intro L hf he hi
    have hz : ∀ k, 1 ≤ k → IsAbZero (L.B k) := by
      rintro (_|k) hk x
      · omega
      have d : (L.bdry k).toFun x = (L.F k).zero := by
        cases k with
        | zero =>
          apply hi
          rw [(L.i 0).map_zero]
          exact (L.exact_F 0 _).mpr ⟨x, rfl⟩
        | succ k => exact hf _ (by omega) _
      obtain ⟨y, rfl⟩ := (L.exact_B k x).mp d
      rw [he _ hk y, (L.p _).map_zero]
    refine ⟨hz, ?_⟩
    intro W g hw k hk
    exact ⟨fun x y _ => (hw k hk x).trans (hw k hk y).symm,
      fun y => ⟨_, (g k).map_zero.trans (hz k hk y).symm⟩⟩
  · intro L R m hf he e1 f0 e0 hs f1 f2 e2
    have h := five L R m hf he
    have a := transfer _ (h 1 le_rfl) (first L e1 f0 e0 hs)
    have hp : IsAbIso (L.p 2) := by
      constructor
      · apply injKer
        intro x hx
        obtain ⟨y, rfl⟩ := (L.exact_E 2 x).mp hx
        rw [f2 y, (L.i 2).map_zero]
      · intro x
        exact (L.exact_B 1 x).mp (f1 _)
    have b := transfer _ (h 2 (by decide)) (transfer _ hp e2)
    exact ⟨h, a, nonzero a, b, nonzero b⟩
  · have z : AbIso ZGrp ZGrp := ⟨_, identIso _⟩
    exact ⟨model ZGrp, model ZGrp, same _, fun _ => identIso _, fun _ => identIso _,
      fun _ _ => identIso _, z, z, nonzero z⟩
  · refine ⟨model trivialGrp, fun _ _ _ => rfl, ?_, fun _ _ _ => rfl, ?_⟩
    all_goals rintro (_|k) _ _ <;> rfl
