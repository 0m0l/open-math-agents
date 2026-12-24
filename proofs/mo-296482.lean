import OMAStatements.S_mo_296482
import Mathlib
-- Credit: @pankajarm
namespace X97w7_296482
open OMA.S_mo_296482

theorem hom_ext {M : MonoidBialg} {V W : ActMod M} (f g : ActHom V W) (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

theorem of_rinv (M : MonoidBialg) (h : ∀ m, ∃ m', M.mul m m' = M.one) : HasAntipode M := by
  choose S hS using h
  refine ⟨S, fun m => ?_, hS⟩
  have e : m = S (S m) := by
    calc m = M.mul m M.one := (M.mul_one m).symm
      _ = M.mul m (M.mul (S m) (S (S m))) := by rw [hS (S m)]
      _ = M.mul (M.mul m (S m)) (S (S m)) := (M.mul_assoc _ _ _).symm
      _ = S (S m) := by rw [hS m, M.one_mul]
  calc M.mul (S m) m = M.mul (S m) (S (S m)) := by rw [← e]
    _ = M.one := hS (S m)


theorem a_one (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) : S M.one = M.one := by
  have h := hS.2 M.one
  rw [M.one_mul] at h
  exact h

theorem a_mul (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (m n : M.Carrier) : S (M.mul m n) = M.mul (S n) (S m) := by
  have h1 : M.mul (M.mul (S (M.mul m n)) (M.mul m n)) (M.mul (S n) (S m)) =
      M.mul (S n) (S m) := by
    rw [hS.1, M.one_mul]
  have h2 : M.mul (M.mul m n) (M.mul (S n) (S m)) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc n (S n) (S m), hS.2, M.one_mul, hS.2]
  rw [M.mul_assoc, h2, M.mul_one] at h1
  exact h1

theorem a_uniq (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (S' : M.Carrier → M.Carrier) (hS' : IsAntipode M S') : S' = S := by
  funext m
  calc S' m = M.mul (S' m) M.one := (M.mul_one _).symm
    _ = M.mul (S' m) (M.mul m (S m)) := by rw [hS.2]
    _ = M.mul (M.mul (S' m) m) (S m) := (M.mul_assoc _ _ _).symm
    _ = S m := by rw [hS'.1, M.one_mul]

theorem a_inv (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (m : M.Carrier) : S (S m) = m := by
  calc S (S m) = M.mul (S (S m)) M.one := (M.mul_one _).symm
    _ = M.mul (S (S m)) (M.mul (S m) m) := by rw [hS.1]
    _ = M.mul (M.mul (S (S m)) (S m)) m := (M.mul_assoc _ _ _).symm
    _ = m := by rw [hS.1, M.one_mul]

def ginv (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (V W : ActMod M) (h : V.Carrier → W.Carrier) : ActHom (tensorMod (regMod M) V) W :=
  ⟨fun p => W.act p.1 (h (V.act (S p.1) p.2)), fun n p => by
    rcases p with ⟨(a : M.Carrier), v⟩
    show W.act (M.mul n a) (h (V.act (S (M.mul n a)) (V.act n v))) = W.act n (W.act a (h (V.act (S a) v)))
    rw [a_mul M S hS, V.act_mul, ← V.act_mul (S n) n, hS.1, V.act_one, W.act_mul]⟩

theorem ginv_left (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (V W : ActMod M) (f : (ihomMod V W).Carrier) :
    ginv M S hS V W (fiberComp V W f) = f := by
  apply hom_ext
  funext p
  rcases p with ⟨(a : M.Carrier), v⟩
  show W.act a (f.fn (M.one, V.act (S a) v)) = f.fn (a, v)
  rw [← f.map_act a (M.one, V.act (S a) v)]
  show f.fn (M.mul a M.one, V.act a (V.act (S a) v)) = f.fn (a, v)
  rw [M.mul_one, ← V.act_mul, hS.2, V.act_one]

theorem ginv_right (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (V W : ActMod M) (h : V.Carrier → W.Carrier) :
    fiberComp V W (ginv M S hS V W h) = h := by
  funext v
  show W.act M.one (h (V.act (S M.one) v)) = h v
  rw [a_one M S hS, V.act_one, W.act_one]


theorem ha_ffc (M : MonoidBialg) (hA : HasAntipode M) : FiberFunctorClosed M := by
  obtain ⟨S, hS⟩ := hA
  intro V W
  exact ⟨ginv M S hS V W, ginv_left M S hS V W, ginv_right M S hS V W⟩

theorem ffc_ha (M : MonoidBialg) (hF : FiberFunctorClosed M) : HasAntipode M := by
  apply of_rinv
  -- left cancellation
  have hcan : ∀ n u u', M.mul n u = M.mul n u' → u = u' := by
    obtain ⟨g, _, hg⟩ := hF (regMod M) (trivMod M M.Carrier)
    set f := g id
    have hf : ∀ v, f.fn (M.one, v) = v := fun v => congrFun (hg id) v
    have key : ∀ n v, f.fn (M.mul n M.one, M.mul n v) = v := by
      intro n v
      have := f.map_act n (M.one, v)
      change f.fn (M.mul n M.one, M.mul n v) = f.fn (M.one, v) at this
      rw [this]; exact hf v
    intro n u u' huu
    rw [← key n u, ← key n u', huu]
  obtain ⟨g, hg, _⟩ := hF (regMod M) (trivMod M Prop)
  let f1 : (ihomMod (regMod M) (trivMod M Prop)).Carrier := ⟨fun _ => True, fun _ _ => rfl⟩
  let f2 : (ihomMod (regMod M) (trivMod M Prop)).Carrier :=
    ⟨fun p => ∃ c, p.2 = M.mul p.1 c, fun n p => by
      rcases p with ⟨(a : M.Carrier), (u : M.Carrier)⟩
      show (∃ c, M.mul n u = M.mul (M.mul n a) c) = (∃ c, u = M.mul a c)
      apply propext
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, hcan n _ _ (hc.trans (M.mul_assoc n a c))⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [hc]; exact (M.mul_assoc n a c).symm⟩⟩
  have e : fiberComp (regMod M) (trivMod M Prop) f1 = fiberComp (regMod M) (trivMod M Prop) f2 := by
    funext v
    show True = ∃ c, v = M.mul M.one c
    exact propext ⟨fun _ => ⟨v, (M.one_mul v).symm⟩, fun _ => trivial⟩
  have e2 : f1 = f2 := by rw [← hg f1, ← hg f2, e]
  intro m
  have : f2.fn (m, M.one) := by rw [← e2]; trivial
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

theorem ha_pf (M : MonoidBialg) (hA : HasAntipode M) : ProjectionFormula M := by
  obtain ⟨S, hS⟩ := hA
  intro V X
  refine ⟨fun q => (q.2.1, (V.act (S q.2.1) q.1, q.2.2)), fun p => ?_, fun q => ?_⟩
  · rcases p with ⟨a, v, x⟩
    show (a, (V.act (S a) (V.act a v), x)) = (a, (v, x))
    rw [← V.act_mul, hS.1, V.act_one]
  · rcases q with ⟨w, a, x⟩
    show (V.act a (V.act (S a) w), (a, x)) = (w, (a, x))
    rw [← V.act_mul, hS.2, V.act_one]

theorem pf_ha (M : MonoidBialg) (hP : ProjectionFormula M) : HasAntipode M := by
  apply of_rinv
  intro m
  obtain ⟨g, _, hg⟩ := hP (regMod M) Unit
  have := hg (M.one, (m, ()))
  set p := g (M.one, (m, ()))
  have h1 : M.mul p.1 p.2.1 = M.one := congrArg Prod.fst this
  have h2 : p.1 = m := congrArg (fun q => q.2.1) this
  exact ⟨p.2.1, by rw [← h2]; exact h1⟩

theorem ha_fus (M : MonoidBialg) (hA : HasAntipode M) : FusionOpsBijective M := by
  obtain ⟨S, hS⟩ := hA
  refine ⟨fun X Y => ⟨fun q => (q.1.1, q.1.2, M.mul (S q.1.1) q.2.1, q.2.2), fun p => ?_, fun q => ?_⟩,
    fun X Y => ⟨fun q => (q.2.1, (M.mul (S q.2.1) q.1.1, q.1.2), q.2.2), fun p => ?_, fun q => ?_⟩⟩
  · rcases p with ⟨m, x, m', y⟩
    show (m, x, M.mul (S m) (M.mul m m'), y) = (m, x, m', y)
    rw [← M.mul_assoc, hS.1, M.one_mul]
  · rcases q with ⟨⟨m, x⟩, ⟨n, y⟩⟩
    show ((m, x), (M.mul m (M.mul (S m) n), y)) = ((m, x), (n, y))
    rw [← M.mul_assoc, hS.2, M.one_mul]
  · rcases p with ⟨m, ⟨m', x⟩, y⟩
    show (m, (M.mul (S m) (M.mul m m'), x), y) = (m, (m', x), y)
    rw [← M.mul_assoc, hS.1, M.one_mul]
  · rcases q with ⟨⟨n, x⟩, ⟨m, y⟩⟩
    show ((M.mul m (M.mul (S m) n), x), (m, y)) = ((n, x), (m, y))
    rw [← M.mul_assoc, hS.2, M.one_mul]

theorem fus_ha (M : MonoidBialg) (hF : FusionOpsBijective M) : HasAntipode M := by
  apply of_rinv
  intro m
  obtain ⟨g, _, hg⟩ := hF.1 Unit Unit
  have := hg ((m, ()), (M.one, ()))
  set p := g ((m, ()), (M.one, ()))
  rcases p with ⟨a, x, b, y⟩
  have h1 : a = m := congrArg (fun q => q.1.1) this
  have h2 : M.mul a b = M.one := congrArg (fun q => q.2.1) this
  exact ⟨b, by rw [← h1]; exact h2⟩

theorem ha_gal (M : MonoidBialg) (hA : HasAntipode M) : GaloisMapsBijective M := by
  obtain ⟨S, hS⟩ := hA
  refine ⟨⟨fun q => (q.1, M.mul (S q.1) q.2), fun p => ?_, fun q => ?_⟩,
    ⟨fun q => (q.2, M.mul (S q.2) q.1), fun p => ?_, fun q => ?_⟩⟩
  · rcases p with ⟨m, m'⟩
    show (m, M.mul (S m) (M.mul m m')) = (m, m')
    rw [← M.mul_assoc, hS.1, M.one_mul]
  · rcases q with ⟨m, n⟩
    show (m, M.mul m (M.mul (S m) n)) = (m, n)
    rw [← M.mul_assoc, hS.2, M.one_mul]
  · rcases p with ⟨m, m'⟩
    show (m, M.mul (S m) (M.mul m m')) = (m, m')
    rw [← M.mul_assoc, hS.1, M.one_mul]
  · rcases q with ⟨n, m⟩
    show (M.mul m (M.mul (S m) n), m) = (n, m)
    rw [← M.mul_assoc, hS.2, M.one_mul]

theorem gal_ha (M : MonoidBialg) (hG : GaloisMapsBijective M) : HasAntipode M := by
  apply of_rinv
  intro m
  obtain ⟨g, _, hg⟩ := hG.1
  have := hg (m, M.one)
  set p := g (m, M.one)
  rcases p with ⟨a, b⟩
  have h1 : a = m := congrArg Prod.fst this
  have h2 : M.mul a b = M.one := congrArg Prod.snd this
  exact ⟨b, by rw [← h1]; exact h2⟩


def adjEquiv (M : MonoidBialg) (U V W : ActMod M) :
    ActHom (tensorMod U V) W ≃ ActHom U (ihomMod V W) where
  toFun φ := ⟨fun u => ⟨fun p => φ.fn (U.act p.1 u, p.2), fun n p => by
      rcases p with ⟨(a : M.Carrier), v⟩
      show φ.fn (U.act (M.mul n a) u, V.act n v) = W.act n (φ.fn (U.act a u, v))
      rw [U.act_mul]
      exact φ.map_act n (U.act a u, v)⟩, fun m u => by
      apply hom_ext
      funext p
      rcases p with ⟨(a : M.Carrier), v⟩
      show φ.fn (U.act a (U.act m u), v) = φ.fn (U.act (M.mul a m) u, v)
      rw [U.act_mul]⟩
  invFun ψ := ⟨fun q => (ψ.fn q.1).fn (M.one, q.2), fun m q => by
      rcases q with ⟨u, v⟩
      show (ψ.fn (U.act m u)).fn (M.one, V.act m v) = W.act m ((ψ.fn u).fn (M.one, v))
      rw [ψ.map_act m u]
      show (ψ.fn u).fn (M.mul M.one m, V.act m v) = _
      rw [M.one_mul, ← M.mul_one m]
      rw [M.mul_one]
      have := (ψ.fn u).map_act m (M.one, v)
      change (ψ.fn u).fn (M.mul m M.one, V.act m v) = W.act m ((ψ.fn u).fn (M.one, v)) at this
      rw [M.mul_one] at this
      exact this⟩
  left_inv φ := by
    apply hom_ext
    funext q
    rcases q with ⟨u, v⟩
    show φ.fn (U.act M.one u, v) = φ.fn (u, v)
    rw [U.act_one]
  right_inv ψ := by
    apply hom_ext
    funext u
    apply hom_ext
    funext p
    rcases p with ⟨(a : M.Carrier), v⟩
    show (ψ.fn (U.act a u)).fn (M.one, v) = (ψ.fn u).fn (a, v)
    rw [ψ.map_act a u]
    show (ψ.fn u).fn (M.mul M.one a, v) = _
    rw [M.one_mul]

def isoA (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) (V W : ActMod M) :
    ActIso (ihomMod V W) (adjHomMod M S hS V W) where
  toHom := ⟨fiberComp V W, fun m f => by
    funext v
    show f.fn (M.mul M.one m, v) = W.act m (f.fn (M.one, V.act (S m) v))
    rw [← f.map_act m (M.one, V.act (S m) v)]
    show f.fn (M.mul M.one m, v) = f.fn (M.mul m M.one, V.act m (V.act (S m) v))
    rw [M.one_mul, M.mul_one, ← V.act_mul, hS.2, V.act_one]⟩
  invHom := ⟨ginv M S hS V W, fun m h => by
    apply hom_ext
    funext p
    rcases p with ⟨(a : M.Carrier), v⟩
    show W.act a (W.act m (h (V.act (S m) (V.act (S a) v)))) =
      W.act (M.mul a m) (h (V.act (S (M.mul a m)) v))
    rw [a_mul M S hS, V.act_mul, W.act_mul]⟩
  left_inv f := congrArg (fun x => x) (ginv_left M S hS V W f)
  right_inv h := ginv_right M S hS V W h

end X97w7_296482

theorem OMA.solution : type_of% @OMA.S_mo_296482.main := by
  open X97w7_296482 OMA.S_mo_296482 in
  refine ⟨fun M U V W => ⟨adjEquiv M U V W⟩, fun M => ?_, fun M S hS => ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨ha_ffc M, ffc_ha M⟩, ⟨fun h => ha_pf M (ffc_ha M h), fun h => ha_ffc M (pf_ha M h)⟩,
      ⟨fun h => ha_fus M (pf_ha M h), fun h => ha_pf M (fus_ha M h)⟩,
      ⟨fun h => ha_gal M (fus_ha M h), fun h => ha_fus M (gal_ha M h)⟩⟩
  · exact ⟨fun S' hS' => a_uniq M S hS S' hS', a_one M S hS, a_mul M S hS, a_inv M S hS,
      fun V W => ⟨isoA M S hS V W, rfl⟩⟩
  · refine ⟨⟨(true : Bool), (false : Bool), Bool.noConfusion⟩, ⟨id, fun m => ?_, fun m => ?_⟩⟩ <;> cases m <;> rfl
  · refine ⟨fun ⟨S, hS⟩ => ?_, fun h => ?_, fun ⟨f, hf⟩ => ?_⟩
    · have := hS.1 false
      have hb : ∀ b : Bool, (b && false) = true → False := by decide
      exact hb _ this
    · obtain ⟨S, hS⟩ := ffc_ha _ h
      have := hS.1 false
      have hb : ∀ b : Bool, (b && false) = true → False := by decide
      exact hb _ this
    · have e1 := f.map_act false (true, true)
      have e2 := f.map_act false (true, false)
      change f.fn (false, false) = f.fn (true, true) at e1
      change f.fn (false, false) = f.fn (true, false) at e2
      have h1 : f.fn (true, true) = true := congrFun hf true
      have h2 : f.fn (true, false) = false := congrFun hf false
      rw [e1, h1] at e2
      rw [h2] at e2
      cases e2
  · refine ⟨fun p q h => ?_, fun ⟨S, hS⟩ => ?_, fun h => ?_⟩
    · rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      have h1 : a = c := congrArg Prod.fst h
      have h2 : Nat.add a b = Nat.add c d := congrArg Prod.snd h
      subst h1
      exact Prod.ext rfl (Nat.add_left_cancel h2)
    · have := hS.2 (Nat.succ Nat.zero)
      exact absurd (Nat.add_eq_zero_iff.mp this).1 (by decide)
    · obtain ⟨S, hS⟩ := ffc_ha _ h
      have := hS.2 (Nat.succ Nat.zero)
      exact absurd (Nat.add_eq_zero_iff.mp this).1 (by decide)
