import OMAStatements.S_mo_450443
import Mathlib
-- Credit: @pankajarm
namespace OMA.X450443

open OMA.S_mo_450443

lemma fc {α : Type} {m : Nat} (f : Fin m → α) {a b : Fin m} (h : a.val = b.val) : f a = f b := by
  rw [Fin.ext h]

/-! ## Pillar 1 -/

lemma dl_dd (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (f : Fin (n + 3) → M.Carrier) :
    dlFace M n i (dlFace M (n + 1) j f) =
      dlFace M n ⟨j.val - 1, by omega⟩ (dlFace M (n + 1) ⟨i.val, by omega⟩ f) := by
  funext k
  simp only [dlFace]
  split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | (apply fc <;> simp <;> omega)
    | (congr 1 <;> apply fc <;> simp <;> omega)
    | exact (M.mul_assoc _ _ _).symm
    | exact (M.mul_assoc _ _ _)

lemma mi_dd (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (f : Fin (n + 3) → M.Carrier) :
    milnorFace M n i (milnorFace M (n + 1) j f) =
      milnorFace M n ⟨j.val - 1, by omega⟩ (milnorFace M (n + 1) ⟨i.val, by omega⟩ f) := by
  funext k
  simp only [milnorFace]
  split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | (apply fc <;> simp <;> omega)

lemma ds_all (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlFace M n ⟨i.val, by omega⟩ (dlDegen M n i f) = f ∧
    dlFace M n ⟨i.val + 1, by omega⟩ (dlDegen M n i f) = f ∧
    milnorFace M n ⟨i.val, by omega⟩ (milnorDegen M n i f) = f ∧
    milnorFace M n ⟨i.val + 1, by omega⟩ (milnorDegen M n i f) = f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> simp only [dlFace, dlDegen, milnorFace, milnorDegen] <;>
    split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | (apply fc <;> simp <;> omega)
    | (rw [M.mul_one] <;> apply fc <;> simp <;> omega)
    | (rw [M.one_mul] <;> apply fc <;> simp <;> omega)

lemma act_all (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h1 h2 : M.Carrier) :
    dlAct M n f M.one = f ∧
    dlAct M n (dlAct M n f h1) h2 = dlAct M n f (M.mul h1 h2) ∧
    milnorAct M n f M.one = f ∧
    milnorAct M n (milnorAct M n f h1) h2 = milnorAct M n f (M.mul h1 h2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> simp only [dlAct, milnorAct] <;>
    (try split_ifs) <;> simp [M.mul_one, M.mul_assoc]

lemma face_act (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier)
    (h : M.Carrier) :
    dlFace M n i (dlAct M (n + 1) f h) = dlAct M n (dlFace M n i f) h ∧
    milnorFace M n i (milnorAct M (n + 1) f h) = milnorAct M n (milnorFace M n i f) h := by
  refine ⟨?_, ?_⟩ <;> funext k <;> simp only [dlFace, dlAct, milnorFace, milnorAct] <;>
    split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | rfl
    | (apply fc <;> simp <;> omega)
    | (congr 1 <;> apply fc <;> simp <;> omega)
    | exact (M.mul_assoc _ _ _).symm
    | exact (M.mul_assoc _ _ _)

lemma degen_act (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier)
    (h : M.Carrier) :
    dlDegen M n i (dlAct M n f h) = dlAct M (n + 1) (dlDegen M n i f) h ∧
    milnorDegen M n i (milnorAct M n f h) = milnorAct M (n + 1) (milnorDegen M n i f) h := by
  refine ⟨?_, ?_⟩ <;> funext k <;> simp only [dlDegen, dlAct, milnorDegen, milnorAct] <;>
    split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | rfl
    | (apply fc <;> simp <;> omega)
    | (congr 1 <;> apply fc <;> simp <;> omega)

theorem pillar1 : Pillar1SimplicialStructuresAndEquivariance := by
  unfold Pillar1SimplicialStructuresAndEquivariance
  exact ⟨fun M n i j hij f => ⟨dl_dd M n i j hij f, mi_dd M n i j hij f⟩, ds_all, act_all,
    face_act, degen_act⟩

end OMA.X450443
namespace OMA.X450443

open OMA.S_mo_450443

/-! ## Pillar 2 -/

lemma aux_congr (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) {d d' : Nat}
    (h : d = d') (hd : d ≤ n) (hd' : d' ≤ n) :
    suffixProdAux M n f d hd = suffixProdAux M n f d' hd' := by
  subst h; rfl

lemma phi_last (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Fin (n + 1))
    (hk : k.val = n) : dlToMilnor M n f k = f k := by
  unfold dlToMilnor
  rw [aux_congr M n f (show n - k.val = 0 by omega) _ (Nat.zero_le n)]
  show f ⟨n, _⟩ = f k
  apply fc; simp; omega

lemma phi_step (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Fin (n + 1))
    (hk : k.val < n) :
    dlToMilnor M n f k = M.mul (f k) (dlToMilnor M n f ⟨k.val + 1, by omega⟩) := by
  unfold dlToMilnor
  rw [aux_congr M n f (show n - k.val = (n - (k.val + 1)) + 1 by omega) _ (by omega)]
  show M.mul (f ⟨n - (n - (k.val + 1) + 1), _⟩) _ = _
  congr 1
  apply fc; simp; omega

lemma phi_fold (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (x y : Fin (n + 1))
    (h : y.val = x.val + 1) : M.mul (f x) (dlToMilnor M n f y) = dlToMilnor M n f x := by
  rw [phi_step M n f x (by omega)]
  congr 1
  apply fc; simp; omega

lemma phi_fold_last (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (x : Fin (n + 1))
    (h : x.val = n) : f x = dlToMilnor M n f x := (phi_last M n f x h).symm

lemma pfl (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (a : Nat) (ha : a < n + 1)
    (h : a = n) : f ⟨a, ha⟩ = dlToMilnor M n f ⟨a, ha⟩ := (phi_last M n f _ h).symm

lemma pf (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (a b : Nat) (ha : a < n + 1)
    (hb : b < n + 1) (h : b = a + 1) :
    M.mul (f ⟨a, ha⟩) (dlToMilnor M n f ⟨b, hb⟩) = dlToMilnor M n f ⟨a, ha⟩ :=
  phi_fold M n f _ _ h

lemma phi_unique (M : MonoidOps) (n : Nat) (f g : Fin (n + 1) → M.Carrier)
    (hlast : ∀ k : Fin (n + 1), k.val = n → g k = f k)
    (hstep : ∀ k : Fin (n + 1), (hk : k.val < n) →
      g k = M.mul (f k) (g ⟨k.val + 1, by omega⟩)) :
    dlToMilnor M n f = g := by
  suffices H : ∀ d : Nat, ∀ k : Fin (n + 1), n - k.val = d → dlToMilnor M n f k = g k by
    funext k; exact H _ k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [phi_last M n f k (by omega), hlast k (by omega)]
  | succ d ih =>
    intro k hk
    rw [phi_step M n f k (by omega), hstep k (by omega), ih _ (by simp; omega)]

lemma p2_act (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    dlToMilnor M n (dlAct M n f h) = milnorAct M n (dlToMilnor M n f) h := by
  apply phi_unique
  · intro k hk
    simp only [milnorAct, dlAct, if_pos hk]
    rw [phi_last M n f k hk]
  · intro k hk
    simp only [milnorAct, dlAct, if_neg (show k.val ≠ n by omega)]
    rw [phi_step M n f k hk, M.mul_assoc]

lemma p2_face (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) :
    dlToMilnor M n (dlFace M n i f) = milnorFace M n i (dlToMilnor M (n + 1) f) := by
  apply phi_unique
  all_goals
    intro k hk
    simp only [milnorFace, dlFace]
    split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only
          [M.mul_assoc, pf M (n + 1) f, pfl M (n + 1) f] <;>
        first
        | rfl
        | (apply fc <;> simp <;> omega))

lemma p2_degen (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlToMilnor M (n + 1) (dlDegen M n i f) = milnorDegen M n i (dlToMilnor M n f) := by
  apply phi_unique
  all_goals
    intro k hk
    simp only [milnorDegen, dlDegen]
    split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only
          [M.mul_assoc, M.one_mul, pf M n f, pfl M n f] <;>
        first
        | rfl
        | (apply fc <;> simp <;> omega))

theorem pillar2 : Pillar2GeneralNStageComparisonFormula := by
  unfold Pillar2GeneralNStageComparisonFormula
  exact ⟨p2_act, p2_face, p2_degen, fun M f => ⟨rfl, rfl⟩⟩

end OMA.X450443
namespace OMA.X450443

open OMA.S_mo_450443

/-! ## Pillar 3 -/

lemma g_cancel (G : GroupOps) (a b : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) b = a := by
  rw [G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]

lemma g_cancel2 (G : GroupOps) (a b c : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) (G.toMonoid.mul b c) = G.toMonoid.mul a c := by
  rw [← G.toMonoid.mul_assoc, g_cancel]

lemma g_inv_mul (G : GroupOps) (a b : G.toMonoid.Carrier) :
    G.inv (G.toMonoid.mul a b) = G.toMonoid.mul (G.inv b) (G.inv a) := by
  have h1 : G.toMonoid.mul (G.toMonoid.mul a b) (G.toMonoid.mul (G.inv b) (G.inv a))
      = G.toMonoid.one := by
    rw [G.toMonoid.mul_assoc, ← G.toMonoid.mul_assoc b, G.mul_right_inv, G.toMonoid.one_mul,
      G.mul_right_inv]
  calc G.inv (G.toMonoid.mul a b)
      = G.toMonoid.mul (G.inv (G.toMonoid.mul a b)) G.toMonoid.one := (G.toMonoid.mul_one _).symm
    _ = G.toMonoid.mul (G.toMonoid.mul (G.inv (G.toMonoid.mul a b)) (G.toMonoid.mul a b))
          (G.toMonoid.mul (G.inv b) (G.inv a)) := by rw [G.toMonoid.mul_assoc, h1]
    _ = _ := by rw [G.mul_left_inv, G.toMonoid.one_mul]

lemma p3_left (G : GroupOps) (n : Nat) (f : Fin (n + 1) → G.toMonoid.Carrier) :
    milnorToDL G n (dlToMilnor G.toMonoid n f) = f := by
  funext k
  simp only [milnorToDL]
  split_ifs with hk
  · rw [phi_step G.toMonoid n f k hk, G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.mul_one]
  · exact phi_last G.toMonoid n f k (by omega)

lemma p3_right (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) :
    dlToMilnor G.toMonoid n (milnorToDL G n x) = x := by
  apply phi_unique
  · intro k hk
    simp only [milnorToDL, dif_neg (show ¬ k.val < n by omega)]
  · intro k hk
    simp only [milnorToDL, dif_pos hk]
    rw [g_cancel]

lemma p3_act (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier)
    (h : G.toMonoid.Carrier) :
    milnorToDL G n (milnorAct G.toMonoid n x h) = dlAct G.toMonoid n (milnorToDL G n x) h := by
  funext k
  simp only [milnorToDL, milnorAct, dlAct]
  split_ifs with h1 h2 h2
  · omega
  · rw [g_inv_mul, G.toMonoid.mul_assoc, ← G.toMonoid.mul_assoc h, G.mul_right_inv,
      G.toMonoid.one_mul]
  · rfl
  · omega

lemma p3_face (G : GroupOps) (n : Nat) (i : Fin (n + 2)) (x : Fin (n + 2) → G.toMonoid.Carrier) :
    milnorToDL G n (milnorFace G.toMonoid n i x) =
      dlFace G.toMonoid n i (milnorToDL G (n + 1) x) := by
  funext k
  simp only [milnorToDL, milnorFace, dlFace]
  split_ifs <;> (try simp only [Fin.val_mk] at *) <;>
    first
    | (exfalso; omega)
    | rfl
    | (apply fc <;> simp <;> omega)
    | (congr 1 <;> (try congr 1) <;> apply fc <;> simp <;> omega)
    | (rw [g_cancel2] <;> congr 1 <;> (try congr 1) <;> apply fc <;> simp <;> omega)
    | (rw [g_cancel] <;> apply fc <;> simp <;> omega)

lemma p3_orbit (G : GroupOps) (n : Nat) (x y : Fin (n + 1) → G.toMonoid.Carrier) :
    (∃ h : G.toMonoid.Carrier, milnorAct G.toMonoid n x h = y) ↔
    dlBaseProj G.toMonoid n (milnorToDL G n x) = dlBaseProj G.toMonoid n (milnorToDL G n y) := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [p3_act]
    funext k
    simp only [dlBaseProj, dlAct, if_neg (show k.val ≠ n by omega)]
  · intro H
    have hr : ∀ k : Nat, (hk : k < n) →
        G.toMonoid.mul (x ⟨k, by omega⟩) (G.inv (x ⟨k + 1, by omega⟩)) =
        G.toMonoid.mul (y ⟨k, by omega⟩) (G.inv (y ⟨k + 1, by omega⟩)) := by
      intro k hk
      have := congrFun H ⟨k, hk⟩
      simpa [dlBaseProj, milnorToDL, hk] using this
    refine ⟨G.toMonoid.mul (G.inv (x ⟨n, by omega⟩)) (y ⟨n, by omega⟩), ?_⟩
    suffices S : ∀ d : Nat, ∀ k : Nat, (hk : k < n + 1) → n - k = d →
        G.toMonoid.mul (x ⟨k, hk⟩)
          (G.toMonoid.mul (G.inv (x ⟨n, by omega⟩)) (y ⟨n, by omega⟩)) = y ⟨k, hk⟩ by
      funext k
      exact S _ k.val k.isLt rfl
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have : k = n := by omega
      subst this
      rw [← G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.one_mul]
    | succ d ih =>
      intro k hk hd
      have hkn : k < n := by omega
      have e1 := ih (k + 1) (by omega) (by omega)
      rw [← g_cancel G (x ⟨k, hk⟩) (x ⟨k + 1, by omega⟩), G.toMonoid.mul_assoc, e1, hr k hkn,
        g_cancel]

theorem pillar3 : Pillar3GroupInverseAndBaseOrbitIdentification := by
  unfold Pillar3GroupInverseAndBaseOrbitIdentification
  exact ⟨p3_left, p3_right, p3_act, p3_face, p3_orbit⟩

/-! ## Pillar 4 -/

lemma surj_inv (M : MonoidOps)
    (hs : ∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) :
    ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one := by
  have left : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one := by
    intro a
    obtain ⟨f, hf⟩ := hs (fun k => if k.val = 0 then M.one else a)
    have h0 := congrFun hf ⟨0, by decide⟩
    have h1 := congrFun hf ⟨1, by decide⟩
    have e0 : dlToMilnor M 1 f ⟨0, by decide⟩ = M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := rfl
    have e1 : dlToMilnor M 1 f ⟨1, by decide⟩ = f ⟨1, by decide⟩ := rfl
    rw [e0] at h0
    rw [e1] at h1
    simp only [if_pos rfl] at h0
    simp only [show ((⟨1, by decide⟩ : Fin 2).val = 0) = False by decide, if_false] at h1
    rw [h1] at h0
    exact ⟨_, h0⟩
  intro a
  obtain ⟨b, hb⟩ := left a
  obtain ⟨c, hc⟩ := left b
  have hca : c = a := by
    calc c = M.mul c M.one := (M.mul_one c).symm
      _ = M.mul c (M.mul b a) := by rw [hb]
      _ = M.mul (M.mul c b) a := (M.mul_assoc _ _ _).symm
      _ = a := by rw [hc, M.one_mul]
  refine ⟨b, hb, ?_⟩
  rw [← hca]; exact hc

noncomputable def mkG (M : MonoidOps)
    (hinv : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) :
    GroupOps where
  toMonoid := M
  inv := fun a => Classical.choose (hinv a)
  mul_left_inv := fun a => (Classical.choose_spec (hinv a)).1
  mul_right_inv := fun a => (Classical.choose_spec (hinv a)).2

lemma inv_bij (M : MonoidOps)
    (hinv : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one)
    (n : Nat) :
    (∀ f g : Fin (n + 1) → M.Carrier, dlToMilnor M n f = dlToMilnor M n g → f = g) ∧
    (∀ y : Fin (n + 1) → M.Carrier, ∃ f : Fin (n + 1) → M.Carrier, dlToMilnor M n f = y) := by
  constructor
  · intro f g hfg
    have e1 : milnorToDL (mkG M hinv) n (dlToMilnor M n f) = f := p3_left (mkG M hinv) n f
    have e2 : milnorToDL (mkG M hinv) n (dlToMilnor M n g) = g := p3_left (mkG M hinv) n g
    rw [← e1, ← e2, hfg]
  · intro y
    exact ⟨milnorToDL (mkG M hinv) n y, p3_right (mkG M hinv) n y⟩

lemma p4_gen (M : MonoidOps) :
    ((∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) ↔
     (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one)) ∧
    ((∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) ↔
     (∀ (n : Nat),
       (∀ f g : Fin (n + 1) → M.Carrier, dlToMilnor M n f = dlToMilnor M n g → f = g) ∧
       (∀ y : Fin (n + 1) → M.Carrier, ∃ f : Fin (n + 1) → M.Carrier, dlToMilnor M n f = y))) :=
  ⟨⟨surj_inv M, fun h => (inv_bij M h 1).2⟩, ⟨fun h n => inv_bij M h n, fun h => surj_inv M (h 1).2⟩⟩

lemma fin2_ext {α : Type} (f g : Fin 2 → α) (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩)
    (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩) : f = g := by
  funext k
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

lemma p4_add :
    (∀ f g : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f = dlToMilnor natAddMonoid 1 g → f = g) ∧
    (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f ≠ y) := by
  constructor
  · intro f g hfg
    have h0 := congrFun hfg ⟨0, by decide⟩
    have h1 := congrFun hfg ⟨1, by decide⟩
    change f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ at h0
    change f ⟨1, by decide⟩ = g ⟨1, by decide⟩ at h1
    exact fin2_ext f g (by omega) h1
  · refine ⟨fun k => if k.val = 0 then 0 else 1, fun f hf => ?_⟩
    have h0 := congrFun hf ⟨0, by decide⟩
    have h1 := congrFun hf ⟨1, by decide⟩
    change f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = 0 at h0
    change f ⟨1, by decide⟩ = 1 at h1
    omega

lemma p4_mul :
    (∃ f g : Fin 2 → Nat, f ≠ g ∧ dlToMilnor natMulMonoid 1 f = dlToMilnor natMulMonoid 1 g) ∧
    (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natMulMonoid 1 f ≠ y) := by
  constructor
  · refine ⟨fun _ => 0, fun k => if k.val = 0 then 1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, by decide⟩
      simp at this
    · apply fin2_ext
      · show 0 * 0 = 1 * 0
        rfl
      · rfl
  · refine ⟨fun k => if k.val = 0 then 1 else 0, fun f hf => ?_⟩
    have h0 := congrFun hf ⟨0, by decide⟩
    have h1 := congrFun hf ⟨1, by decide⟩
    change f ⟨0, by decide⟩ * f ⟨1, by decide⟩ = 1 at h0
    change f ⟨1, by decide⟩ = 0 at h1
    rw [h1] at h0
    simp at h0

theorem pillar4 : Pillar4MonoidVsGroupDichotomy := by
  unfold Pillar4MonoidVsGroupDichotomy
  exact ⟨p4_gen, p4_add, p4_mul⟩

end OMA.X450443

theorem OMA.solution : type_of% @OMA.S_mo_450443.main :=
  ⟨OMA.X450443.pillar1, OMA.X450443.pillar2, OMA.X450443.pillar3, OMA.X450443.pillar4⟩
