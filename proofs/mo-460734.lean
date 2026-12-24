import OMAStatements.S_mo_460734
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_460734

theorem x8_hom_zero {R : CommRing} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, N.add_comm _ N.zero, N.zero_add]
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
    N.zero_add, N.zero_add] at h2
  exact h2

theorem x8_smul_zero {R : CommRing} (M : RMod R) (r : R.carrier) : M.smul r M.zero = M.zero := by
  have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
    M.zero_add, M.zero_add] at h2
  exact h2

theorem x8_tensorMap_comp {R : CommRing} {M M' M'' N N' N'' : RMod R}
    (f : RModHom M M') (g : RModHom N N') (f' : RModHom M' M'') (g' : RModHom N' N'')
    (h : RModHom M M'') (k : RModHom N N'')
    (hf : ∀ x, f'.toFun (f.toFun x) = h.toFun x) (hg : ∀ y, g'.toFun (g.toFun y) = k.toFun y)
    (t : (modTensor M N).carrier) :
    (tensorMap f' g').toFun ((tensorMap f g).toFun t) = (tensorMap h k).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  show Quot.mk _ ((l.map (fun p => (f.toFun p.1, g.toFun p.2))).map
      (fun p => (f'.toFun p.1, g'.toFun p.2))) = Quot.mk _ (l.map (fun p => (h.toFun p.1, k.toFun p.2)))
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [hf, hg]

theorem x8_tensorMap_comp_id {R : CommRing} {M M' N N' : RMod R}
    (f : RModHom M M') (g : RModHom N N') (f' : RModHom M' M) (g' : RModHom N' N)
    (hf : ∀ x, f'.toFun (f.toFun x) = x) (hg : ∀ y, g'.toFun (g.toFun y) = y)
    (t : (modTensor M N).carrier) :
    (tensorMap f' g').toFun ((tensorMap f g).toFun t) = t := by
  revert t
  refine Quot.ind (fun l => ?_)
  show Quot.mk _ ((l.map (fun p => (f.toFun p.1, g.toFun p.2))).map
      (fun p => (f'.toFun p.1, g'.toFun p.2))) = Quot.mk _ l
  rw [List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro p _
  simp [hf, hg]

/-! Generic inverse-sequence lemmas -/

theorem x8_seq_unique {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (N : ℕ)
    (hinj : ∀ i, N ≤ i → ∀ a b, f i a = f i b → a = b)
    (s t : ∀ i, X i) (hs : ∀ i, f i (s (i+1)) = s i) (ht : ∀ i, f i (t (i+1)) = t i)
    (hN : s N = t N) : ∀ i, s i = t i := by
  have up : ∀ k, s (N + k) = t (N + k) := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih => exact hinj (N+k) (by omega) _ _ (by have e1 := hs (N+k); have e2 := ht (N+k); exact e1.trans (ih.trans e2.symm))
  have down : ∀ k i, i + k = N → s i = t i := by
    intro k
    induction k with
    | zero => intro i h; subst h; exact hN
    | succ k ih => intro i h; rw [← hs i, ← ht i, ih (i+1) (by omega)]
  intro i
  by_cases h : N ≤ i
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact up k
  · exact down (N - i) i (by omega)

def x8Down {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (i : ℕ) : (m : ℕ) → i ≤ m → X m → X i
  | 0, h, x => cast (congrArg X (show 0 = i by omega)) x
  | m+1, h, x => if h' : m + 1 = i then cast (congrArg X h') x
      else x8Down f i m (by omega) (f m x)

def x8Up {X : ℕ → Type} (N : ℕ) (g : ∀ i, N ≤ i → X i → X (i+1)) (y : X N) :
    (m : ℕ) → N ≤ m → X m
  | 0, h => cast (congrArg X (show N = 0 by omega)) y
  | m+1, h => if h' : N = m + 1 then cast (congrArg X h') y
      else g m (by omega) (x8Up N g y m (by omega))

theorem x8_down_self {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (i : ℕ) (h : i ≤ i) (x : X i) :
    x8Down f i i h x = x := by
  cases i with
  | zero => rfl
  | succ m => simp [x8Down]

theorem x8_down_succ {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (i m : ℕ) (h : i ≤ m + 1)
    (h2 : i ≤ m) (x : X (m+1)) :
    x8Down f i (m+1) h x = x8Down f i m h2 (f m x) := by
  rw [x8Down, dif_neg (by omega)]

theorem x8_down_step {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (i : ℕ) :
    ∀ (m : ℕ) (h : i + 1 ≤ m) (h2 : i ≤ m) (x : X m),
      f i (x8Down f (i+1) m h x) = x8Down f i m h2 x := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h h2 x
    by_cases hm : i = m
    · subst hm
      rw [x8_down_self, x8_down_succ f i i h2 (le_refl i), x8_down_self]
    · rw [x8_down_succ f (i+1) m h (by omega), ih (by omega) (by omega),
        x8_down_succ f i m h2 (by omega)]

theorem x8_up_succ {X : ℕ → Type} (N : ℕ) (g : ∀ i, N ≤ i → X i → X (i+1)) (y : X N)
    (m : ℕ) (h : N ≤ m + 1) (h2 : N ≤ m) :
    x8Up N g y (m+1) h = g m h2 (x8Up N g y m h2) := by
  rw [x8Up, dif_neg (by omega)]

theorem x8_up_self {X : ℕ → Type} (N : ℕ) (g : ∀ i, N ≤ i → X i → X (i+1)) (y : X N)
    (h : N ≤ N) : x8Up N g y N h = y := by
  cases N with
  | zero => rfl
  | succ m => simp [x8Up]

theorem x8_seq_exists {X : ℕ → Type} (f : ∀ i, X (i+1) → X i) (N : ℕ)
    (g : ∀ i, N ≤ i → X i → X (i+1)) (hg : ∀ i h x, f i (g i h x) = x) (y : X N) :
    ∃ s : ∀ i, X i, (∀ i, f i (s (i+1)) = s i) ∧ s N = y := by
  have E1 : ∀ i m (h1 : i ≤ m) (h2 : N ≤ m) (h1' : i ≤ m + 1) (h2' : N ≤ m + 1),
      x8Down f i (m+1) h1' (x8Up N g y (m+1) h2') = x8Down f i m h1 (x8Up N g y m h2) := by
    intro i m h1 h2 h1' h2'
    rw [x8_down_succ f i m h1' h1, x8_up_succ N g y m h2' h2, hg]
  have E2 : ∀ i m (h1 : i ≤ m) (h2 : N ≤ m) k (h1' : i ≤ m + k) (h2' : N ≤ m + k),
      x8Down f i (m+k) h1' (x8Up N g y (m+k) h2') = x8Down f i m h1 (x8Up N g y m h2) := by
    intro i m h1 h2 k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro h1' h2'; rw [← ih (by omega) (by omega)]; exact E1 _ _ _ _ _ _
  have E3 : ∀ i m m' (h1 : i ≤ m) (h2 : N ≤ m) (h1' : i ≤ m') (h2' : N ≤ m'), m ≤ m' →
      x8Down f i m' h1' (x8Up N g y m' h2') = x8Down f i m h1 (x8Up N g y m h2) := by
    intro i m m' h1 h2 h1' h2' hmm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm
    exact E2 i m h1 h2 k h1' h2'
  refine ⟨fun i => x8Down f i (i + N) (by omega) (x8Up N g y (i + N) (by omega)), ?_, ?_⟩
  · intro i
    show f i (x8Down f (i+1) (i + 1 + N) _ _) = _
    rw [x8_down_step f i (i + 1 + N) (by omega) (by omega)]
    exact E3 _ _ _ _ _ _ _ (by omega)
  · show x8Down f N (N + N) _ _ = y
    rw [E3 N N (N+N) (le_refl N) (le_refl N) _ _ (by omega), x8_down_self, x8_up_self]

end OMA.S_mo_460734
namespace OMA.S_mo_460734

def x8ConeDeg {R : CommRing} {S : CoalgInvSys R} {D : GradedCoalg R} (cone : CoalgCone S D)
    (d : ℕ) : RModHom (D.deg d) (invLimMod S d) where
  toFun x := ⟨fun i => ((cone.leg i).degMap d).toFun x, fun i => cone.compat i d x⟩
  map_add x y := Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_add x y)
  map_smul r x := Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_smul r x)

def x8ConeHom {R : CommRing} {S : CoalgInvSys R} (L : LimCoalgStruct S)
    (hinj : ∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2)
    {D : GradedCoalg R} (cone : CoalgCone S D) : GradedCoalgHom D L.toGradedCoalg where
  degMap := x8ConeDeg cone
  map_comul a b x := hinj a b _ _ (Subtype.ext (funext fun i => by
      show (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((tensorMap (x8ConeDeg cone a) (x8ConeDeg cone b)).toFun ((D.comul a b).toFun x)) =
        (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((L.comul a b).toFun ((x8ConeDeg cone (a+b)).toFun x))
      rw [x8_tensorMap_comp _ _ _ _ ((cone.leg i).degMap a) ((cone.leg i).degMap b)
        (fun _ => rfl) (fun _ => rfl), (cone.leg i).map_comul, L.compat_comul]
      rfl))
  map_counit x := by
    show L.counit _ = D.counit x
    rw [L.compat_counit]
    exact (cone.leg 0).map_counit x

theorem x8_part1 : ∀ (R : CommRing) (S : CoalgInvSys R) (L : LimCoalgStruct S),
      (∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) →
      ∀ (D : GradedCoalg R) (cone : CoalgCone S D),
        ∃ u : GradedCoalgHom D L.toGradedCoalg,
          (∀ i d x, ((u.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) ∧
          (∀ v : GradedCoalgHom D L.toGradedCoalg,
            (∀ i d x, ((v.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) →
            ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x) := by
  intro R S L hinj D cone
  refine ⟨x8ConeHom L hinj cone, fun i d x => rfl, fun v hv d x => Subtype.ext (funext fun i => ?_)⟩
  rw [hv]
  rfl

/-! Part 2 -/

def x8Comp {R : CommRing} {M N P : RMod R} (g : RModHom N P) (f : RModHom M N) : RModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

theorem x8_lim_ext {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (d N : ℕ) (hN : st.bound d ≤ N) (x y : (invLimMod S d).carrier) (h : x.1 N = y.1 N) :
    x = y :=
  Subtype.ext (funext (x8_seq_unique (X := fun i => ((S.obj i).deg d).carrier)
    (fun i => ((S.step i).degMap d).toFun) N
    (fun i hi a b hab => by
      rw [← st.left_inv d i (le_trans hN hi) a, hab, st.left_inv]) x.1 y.1 x.2 y.2 h))

theorem x8_lim_exists {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (d N : ℕ) (hN : st.bound d ≤ N) (y : ((S.obj N).deg d).carrier) :
    ∃ x : (invLimMod S d).carrier, x.1 N = y := by
  obtain ⟨s, hs, hsN⟩ := x8_seq_exists (X := fun i => ((S.obj i).deg d).carrier)
    (fun i => ((S.step i).degMap d).toFun) N
    (fun i hi => (st.inv d i (le_trans hN hi)).toFun) (fun i hi x => st.right_inv d i _ x) y
  exact ⟨⟨s, hs⟩, hsN⟩

noncomputable def x8Psi {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (d N : ℕ) (hN : st.bound d ≤ N) : RModHom ((S.obj N).deg d) (invLimMod S d) where
  toFun y := Classical.choose (x8_lim_exists S st d N hN y)
  map_add y z := x8_lim_ext S st d N hN _ _ (by
    rw [Classical.choose_spec (x8_lim_exists S st d N hN _)]
    show _ = ((S.obj N).deg d).add ((Classical.choose (x8_lim_exists S st d N hN y)).1 N)
      ((Classical.choose (x8_lim_exists S st d N hN z)).1 N)
    rw [Classical.choose_spec (x8_lim_exists S st d N hN y),
      Classical.choose_spec (x8_lim_exists S st d N hN z)])
  map_smul r y := x8_lim_ext S st d N hN _ _ (by
    rw [Classical.choose_spec (x8_lim_exists S st d N hN _)]
    show _ = ((S.obj N).deg d).smul r ((Classical.choose (x8_lim_exists S st d N hN y)).1 N)
    rw [Classical.choose_spec (x8_lim_exists S st d N hN y)])

theorem x8_psi_spec {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (d N : ℕ) (hN : st.bound d ≤ N) (y : ((S.obj N).deg d).carrier) :
    ((x8Psi S st d N hN).toFun y).1 N = y :=
  Classical.choose_spec (x8_lim_exists S st d N hN y)

theorem x8_psi_pi {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (d N : ℕ) (hN : st.bound d ≤ N) (x : (invLimMod S d).carrier) :
    (x8Psi S st d N hN).toFun (x.1 N) = x :=
  x8_lim_ext S st d N hN _ _ (x8_psi_spec S st d N hN _)

theorem x8_tens_ext {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (a b N : ℕ) (ha : st.bound a ≤ N) (hb : st.bound b ≤ N) (y z : invLimTensorCarrier S a b)
    (h : y.1 N = z.1 N) : y = z :=
  Subtype.ext (funext (x8_seq_unique
    (X := fun i => (modTensor ((S.obj i).deg a) ((S.obj i).deg b)).carrier)
    (fun i => (tensorMap ((S.step i).degMap a) ((S.step i).degMap b)).toFun) N
    (fun i hi u v huv => by
      have key : ∀ w, (tensorMap (st.inv a i (le_trans ha hi)) (st.inv b i (le_trans hb hi))).toFun
          ((tensorMap ((S.step i).degMap a) ((S.step i).degMap b)).toFun w) = w := fun w =>
        x8_tensorMap_comp_id _ _ _ _ (st.left_inv a i _) (st.left_inv b i _) w
      rw [← key u, huv, key v]) y.1 z.1 y.2 z.2 h))

theorem x8_cmp_N {R : CommRing} (S : CoalgInvSys R) (a b N : ℕ)
    (t : (modTensor (invLimMod S a) (invLimMod S b)).carrier) :
    (tensorLimCmp S a b t).1 N = (tensorMap (invLimProj S a N) (invLimProj S b N)).toFun t := rfl

theorem x8_cmp_psi {R : CommRing} (S : CoalgInvSys R) (st : DegreewiseStabilization S)
    (a b N : ℕ) (ha : st.bound a ≤ N) (hb : st.bound b ≤ N)
    (w : (modTensor ((S.obj N).deg a) ((S.obj N).deg b)).carrier) :
    (tensorLimCmp S a b ((tensorMap (x8Psi S st a N ha) (x8Psi S st b N hb)).toFun w)).1 N = w := by
  rw [x8_cmp_N]
  exact x8_tensorMap_comp_id _ _ _ _ (x8_psi_spec S st a N ha) (x8_psi_spec S st b N hb) w

theorem x8_counit_level {R : CommRing} (S : CoalgInvSys R) (z : (invLimMod S 0).carrier) :
    ∀ i, (S.obj i).counit (z.1 i) = (S.obj 0).counit (z.1 0) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [← (S.step i).map_counit, z.2 i, ih]

theorem x8_lca_nat {R : CommRing} {C0 C0' M M' : RMod R}
    (ε : C0.carrier → R.carrier) (ε' : C0'.carrier → R.carrier)
    (ha : ∀ x y, ε (C0.add x y) = R.add (ε x) (ε y)) (hs : ∀ r x, ε (C0.smul r x) = R.mul r (ε x))
    (hz : ε C0.zero = R.zero)
    (ha' : ∀ x y, ε' (C0'.add x y) = R.add (ε' x) (ε' y))
    (hs' : ∀ r x, ε' (C0'.smul r x) = R.mul r (ε' x)) (hz' : ε' C0'.zero = R.zero)
    (f : RModHom C0 C0') (g : RModHom M M') (hf : ∀ x, ε' (f.toFun x) = ε x)
    (t : (modTensor C0 M).carrier) :
    g.toFun (leftCounitAction (M := M) ε ha hs hz t) =
      leftCounitAction (M := M') ε' ha' hs' hz' ((tensorMap f g).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  show g.toFun (l.foldr (fun p acc => M.add (M.smul (ε p.1) p.2) acc) M.zero) =
    (l.map (fun p => (f.toFun p.1, g.toFun p.2))).foldr
      (fun p acc => M'.add (M'.smul (ε' p.1) p.2) acc) M'.zero
  induction l with
  | nil => exact x8_hom_zero g
  | cons p t ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [g.map_add, g.map_smul, ih, hf]

theorem x8_rca_nat {R : CommRing} {C0 C0' M M' : RMod R}
    (ε : C0.carrier → R.carrier) (ε' : C0'.carrier → R.carrier)
    (ha : ∀ x y, ε (C0.add x y) = R.add (ε x) (ε y)) (hs : ∀ r x, ε (C0.smul r x) = R.mul r (ε x))
    (hz : ε C0.zero = R.zero)
    (ha' : ∀ x y, ε' (C0'.add x y) = R.add (ε' x) (ε' y))
    (hs' : ∀ r x, ε' (C0'.smul r x) = R.mul r (ε' x)) (hz' : ε' C0'.zero = R.zero)
    (f : RModHom C0 C0') (g : RModHom M M') (hf : ∀ x, ε' (f.toFun x) = ε x)
    (t : (modTensor M C0).carrier) :
    g.toFun (rightCounitAction (M := M) ε ha hs hz t) =
      rightCounitAction (M := M') ε' ha' hs' hz' ((tensorMap g f).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  show g.toFun (l.foldr (fun p acc => M.add (M.smul (ε p.2) p.1) acc) M.zero) =
    (l.map (fun p => (g.toFun p.1, f.toFun p.2))).foldr
      (fun p acc => M'.add (M'.smul (ε' p.2) p.1) acc) M'.zero
  induction l with
  | nil => exact x8_hom_zero g
  | cons p t ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [g.map_add, g.map_smul, ih, hf]

theorem x8_cast_comp {R : CommRing} (S : CoalgInvSys R) (d : ℕ) (x : (invLimMod S d).carrier)
    (i : ℕ) :
    (((Nat.zero_add d).symm ▸ x : (invLimMod S (0 + d)).carrier)).1 i =
      ((Nat.zero_add d).symm ▸ (x.1 i) : ((S.obj i).deg (0 + d)).carrier) := by
  have key : ∀ (m n : ℕ) (e : m = n) (y : (invLimMod S m).carrier),
      ((e ▸ y : (invLimMod S n).carrier)).1 i = (e ▸ (y.1 i) : ((S.obj i).deg n).carrier) := by
    intro m n e y
    subst e
    rfl
  exact key _ _ _ x

noncomputable def x8LimStruct {R : CommRing} (S : CoalgInvSys R)
    (st : DegreewiseStabilization S) : LimCoalgStruct S :=
  let Nf : ℕ → ℕ → ℕ := fun a b => max (st.bound a) (st.bound b)
  have ha : ∀ a b, st.bound a ≤ Nf a b := fun a b => le_max_left _ _
  have hb : ∀ a b, st.bound b ≤ Nf a b := fun a b => le_max_right _ _
  have hΦ : ∀ a b (x : (invLimMod S (a + b)).carrier),
      tensorLimCmp S a b ((tensorMap (x8Psi S st a (Nf a b) (ha a b))
        (x8Psi S st b (Nf a b) (hb a b))).toFun (((S.obj (Nf a b)).comul a b).toFun (x.1 (Nf a b))))
        = invLimComulRaw S a b x := fun a b x =>
    x8_tens_ext S st a b (Nf a b) (ha a b) (hb a b) _ _
      (x8_cmp_psi S st a b (Nf a b) (ha a b) (hb a b) _)
  { comul := fun a b => x8Comp (tensorMap (x8Psi S st a (Nf a b) (ha a b))
        (x8Psi S st b (Nf a b) (hb a b)))
      (x8Comp ((S.obj (Nf a b)).comul a b) (invLimProj S (a + b) (Nf a b)))
    counit := fun x => (S.obj 0).counit (x.1 0)
    counit_add := fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0)
    counit_smul := fun r x => (S.obj 0).counit_smul r (x.1 0)
    counit_zero := (S.obj 0).counit_zero
    left_counit := fun d x => Subtype.ext (funext fun i => by
      have h1 := x8_lca_nat (C0 := invLimMod S 0) (C0' := (S.obj i).deg 0) (M := invLimMod S d) (M' := (S.obj i).deg d)
        (fun x : (invLimMod S 0).carrier => (S.obj 0).counit (x.1 0)) (S.obj i).counit
        (fun x y : (invLimMod S 0).carrier => (S.obj 0).counit_add (x.1 0) (y.1 0))
        (fun r (x : (invLimMod S 0).carrier) => (S.obj 0).counit_smul r (x.1 0)) (S.obj 0).counit_zero
        (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
        (invLimProj S 0 i) (invLimProj S d i) (fun z => x8_counit_level S z i)
      refine (h1 _).trans ?_
      have h2 := congrFun (congrArg Subtype.val (hΦ 0 d ((Nat.zero_add d).symm ▸ x))) i
      refine Eq.trans (congrArg (leftCounitAction (M := (S.obj i).deg d) (S.obj i).counit
        (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero) h2) ?_
      show leftCounitAction _ _ _ _ (((S.obj i).comul 0 d).toFun _) = _
      rw [x8_cast_comp]
      exact (S.obj i).left_counit d (x.1 i))
    right_counit := fun d x => Subtype.ext (funext fun i => by
      have h1 := x8_rca_nat (C0 := invLimMod S 0) (C0' := (S.obj i).deg 0) (M := invLimMod S d) (M' := (S.obj i).deg d)
        (fun x : (invLimMod S 0).carrier => (S.obj 0).counit (x.1 0)) (S.obj i).counit
        (fun x y : (invLimMod S 0).carrier => (S.obj 0).counit_add (x.1 0) (y.1 0))
        (fun r (x : (invLimMod S 0).carrier) => (S.obj 0).counit_smul r (x.1 0)) (S.obj 0).counit_zero
        (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
        (invLimProj S 0 i) (invLimProj S d i) (fun z => x8_counit_level S z i)
      refine (h1 _).trans ?_
      have h2 := congrFun (congrArg Subtype.val (hΦ d 0 x)) i
      refine Eq.trans (congrArg (rightCounitAction (M := (S.obj i).deg d) (S.obj i).counit
        (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero) h2) ?_
      exact (S.obj i).right_counit d (x.1 i))
    compat_comul := fun i a b x => congrArg (fun y => y.1 i) (hΦ a b x)
    compat_counit := fun _ => rfl }

theorem x8_part2 : ∀ (R : CommRing) (S : CoalgInvSys R),
      DegreewiseStabilization S →
      (∀ a b,
        (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
        (∀ y, ∃ t, tensorLimCmp S a b t = y)) ∧
      Nonempty (LimCoalgStruct S) := by
  intro R S st
  refine ⟨fun a b => ?_, ⟨x8LimStruct S st⟩⟩
  have ha : st.bound a ≤ max (st.bound a) (st.bound b) := le_max_left _ _
  have hb : st.bound b ≤ max (st.bound a) (st.bound b) := le_max_right _ _
  set N := max (st.bound a) (st.bound b)
  refine ⟨fun t1 t2 h => ?_, fun y => ⟨(tensorMap (x8Psi S st a N ha) (x8Psi S st b N hb)).toFun
    (y.1 N), x8_tens_ext S st a b N ha hb _ _ (x8_cmp_psi S st a b N ha hb _)⟩⟩
  have key : ∀ t, (tensorMap (x8Psi S st a N ha) (x8Psi S st b N hb)).toFun
      ((tensorLimCmp S a b t).1 N) = t := fun t =>
    x8_tensorMap_comp_id _ _ _ _ (x8_psi_pi S st a N ha) (x8_psi_pi S st b N hb) t
  rw [← key t1, h, key t2]

end OMA.S_mo_460734
namespace OMA.S_mo_460734

def x8F2 : RMod f2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg a := a
  smul r a := r && a
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  smul_add r a b := by cases r <;> cases a <;> cases b <;> rfl
  add_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  mul_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  one_smul a := by cases a <;> rfl

def x8V (n : ℕ) : RMod f2Ring where
  carrier := Fin n → Bool
  zero := fun _ => false
  add f g := fun j => xor (f j) (g j)
  neg f := f
  smul r f := fun j => r && f j
  add_comm f g := funext fun j => Bool.xor_comm _ _
  add_assoc f g h := funext fun j => Bool.xor_assoc _ _ _
  zero_add f := funext fun j => Bool.false_xor _
  add_neg_cancel f := funext fun j => Bool.xor_self _
  smul_add r f g := funext fun j =>
    (by decide : ∀ a b c : Bool, (a && xor b c) = xor (a && b) (a && c)) r (f j) (g j)
  add_smul r s f := funext fun j =>
    (by decide : ∀ a b c : Bool, (xor a b && c) = xor (a && c) (b && c)) r s (f j)
  mul_smul r s f := funext fun j =>
    (by decide : ∀ a b c : Bool, ((a && b) && c) = (a && (b && c))) r s (f j)
  one_smul f := funext fun j => Bool.true_and _

def x8U : RMod f2Ring where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

def x8Deg (n : ℕ) : ℕ → RMod f2Ring
  | 0 => x8F2
  | 1 => x8V n
  | 2 => modTensor (x8V n) (x8V n)
  | _ + 3 => x8U

def x8Zero {R : CommRing} (M N : RMod R) : RModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (x8_smul_zero N r).symm

def x8Id {R : CommRing} (M : RMod R) : RModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def x8LU (M : RMod f2Ring) : RModHom M (modTensor x8F2 M) where
  toFun x := Quot.mk _ [(true, x)]
  map_add x y := by
    show Quot.mk _ [(true, M.add x y)] = Quot.mk _ [(true, x), (true, y)]
    exact Quot.sound (TensorRel.add_right (M := x8F2) (N := M) true x y [])
  map_smul r x := (Quot.sound (TensorRel.smul_left (M := x8F2) r true x [])).symm

def x8RU (M : RMod f2Ring) : RModHom M (modTensor M x8F2) where
  toFun x := Quot.mk _ [(x, true)]
  map_add x y := by
    show Quot.mk _ [(M.add x y, true)] = Quot.mk _ [(x, true), (y, true)]
    exact Quot.sound (TensorRel.add_left (M := M) (N := x8F2) x y true [])
  map_smul _ _ := rfl

def x8Comul (n : ℕ) : (a b : ℕ) → RModHom (x8Deg n (a + b)) (modTensor (x8Deg n a) (x8Deg n b))
  | 0, 0 => x8LU x8F2
  | 0, 1 => x8LU (x8V n)
  | 0, 2 => x8LU (modTensor (x8V n) (x8V n))
  | 1, 0 => x8RU (x8V n)
  | 2, 0 => x8RU (modTensor (x8V n) (x8V n))
  | 1, 1 => x8Id (modTensor (x8V n) (x8V n))
  | _, _ => x8Zero _ _

theorem x8_unit_cancel (M : RMod f2Ring) (x : M.carrier) : M.add (M.smul f2Ring.one x) M.zero = x := by
  rw [M.one_smul, M.add_comm, M.zero_add]

def x8Coalg (n : ℕ) : GradedCoalg f2Ring where
  deg := x8Deg n
  comul := x8Comul n
  counit := fun b => b
  counit_add _ _ := rfl
  counit_smul _ _ := rfl
  counit_zero := rfl
  left_counit d x := by
    match d with
    | 0 => exact x8_unit_cancel _ x
    | 1 => exact x8_unit_cancel _ x
    | 2 => exact x8_unit_cancel _ x
    | _ + 3 => rfl
  right_counit d x := by
    match d with
    | 0 => exact (by decide : ∀ b : Bool, xor (b && true) false = b) x
    | 1 => exact x8_unit_cancel _ x
    | 2 => exact x8_unit_cancel _ x
    | _ + 3 => rfl

def x8Res (n : ℕ) : RModHom (x8V (n+1)) (x8V n) where
  toFun v := fun j => v (Fin.castSucc j)
  map_add _ _ := rfl
  map_smul _ _ := rfl

def x8Ext (n : ℕ) : RModHom (x8V n) (x8V (n+1)) where
  toFun v := fun j => if h : j.val < n then v ⟨j.val, h⟩ else false
  map_add v w := funext fun j => by
    by_cases h : j.val < n
    · simp only [x8V, h, dif_pos]
    · simp only [x8V, h, dif_neg, not_false_eq_true, Bool.xor_false]
  map_smul r v := funext fun j => by
    by_cases h : j.val < n
    · simp only [x8V, h, dif_pos]
    · simp only [x8V, h, dif_neg, not_false_eq_true]
      cases r <;> rfl

theorem x8_res_ext (n : ℕ) (v : (x8V n).carrier) : (x8Res n).toFun ((x8Ext n).toFun v) = v := by
  funext j
  simp [x8Res, x8Ext]

def x8StepDeg (n : ℕ) : (d : ℕ) → RModHom (x8Deg (n+1) d) (x8Deg n d)
  | 0 => x8Id x8F2
  | 1 => x8Res n
  | 2 => tensorMap (x8Res n) (x8Res n)
  | _ + 3 => x8Id x8U

def x8Step (n : ℕ) : GradedCoalgHom (x8Coalg (n+1)) (x8Coalg n) where
  degMap := x8StepDeg n
  map_comul a b x := by
    match a, b with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 0, 2 => rfl
    | 1, 0 => rfl
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, _ + 3 => rfl
    | 1, 2 => rfl
    | 1, _ + 3 => rfl
    | 2, 1 => rfl
    | 2, 2 => rfl
    | 2, _ + 3 => rfl
    | _ + 3, _ => rfl
  map_counit _ := rfl

def x8Sys : CoalgInvSys f2Ring where
  obj := x8Coalg
  step := x8Step

theorem x8_surj : ∀ i d y, ∃ x, ((x8Sys.step i).degMap d).toFun x = y := by
  intro i d y
  match d with
  | 0 => exact ⟨y, rfl⟩
  | 1 => exact ⟨(x8Ext i).toFun y, x8_res_ext i y⟩
  | 2 => exact ⟨(tensorMap (x8Ext i) (x8Ext i)).toFun y,
      x8_tensorMap_comp_id _ _ _ _ (x8_res_ext i) (x8_res_ext i) y⟩
  | _ + 3 => exact ⟨y, rfl⟩

end OMA.S_mo_460734
namespace OMA.S_mo_460734

def x8e (n k : ℕ) : (x8V n).carrier := fun j => decide (j.val = k)

def x8OmL (n : ℕ) : List ((x8V n).carrier × (x8V n).carrier) :=
  (List.range n).map (fun k => (x8e n k, x8e n k))

theorem x8_om_compat (n : ℕ) :
    (tensorMap (x8Res n) (x8Res n)).toFun (Quot.mk (TensorRel (x8V (n+1)) (x8V (n+1))) (x8OmL (n+1)))
      = Quot.mk (TensorRel (x8V n) (x8V n)) (x8OmL n) := by
  have hmap : (x8OmL (n+1)).map (fun p => ((x8Res n).toFun p.1, (x8Res n).toFun p.2)) =
      x8OmL n ++ [((x8V n).zero, (x8V n).zero)] := by
    have hz : x8e n n = (x8V n).zero := by
      funext j
      show decide (j.val = n) = false
      exact decide_eq_false (Nat.ne_of_lt j.isLt)
    simp only [x8OmL, List.range_succ, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rw [← hz]
    rfl
  show Quot.mk _ (List.map _ _) = _
  rw [hmap]
  have e : Quot.mk (TensorRel (x8V n) (x8V n)) (x8OmL n ++ [((x8V n).zero, (x8V n).zero)]) =
      (modTensor (x8V n) (x8V n)).add (Quot.mk _ (x8OmL n))
        (Quot.mk _ [((x8V n).zero, (x8V n).zero)]) := rfl
  rw [e]
  exact ((modTensor (x8V n) (x8V n)).add_comm _ _).trans (Quot.sound (TensorRel.zero_left _ _))

def x8Om : (invLimMod x8Sys 2).carrier :=
  ⟨fun n => Quot.mk (TensorRel (x8V n) (x8V n)) (x8OmL n), fun n => x8_om_compat n⟩

def x8b (b : Bool) : ZMod 2 := if b then 1 else 0

theorem x8b_xor (a b : Bool) : x8b (xor a b) = x8b a + x8b b := by
  cases a <;> cases b <;> decide

theorem x8b_and (a b : Bool) : x8b (a && b) = x8b a * x8b b := by
  cases a <;> cases b <;> decide

def x8EvL (n : ℕ) (l : List ((x8V n).carrier × (x8V n).carrier)) : Fin n → Fin n → ZMod 2 :=
  fun j k => (l.map (fun p => x8b (p.1 j) * x8b (p.2 k))).sum

theorem x8_evl_wd (n : ℕ) (l1 l2 : List ((x8V n).carrier × (x8V n).carrier))
    (h : TensorRel (x8V n) (x8V n) l1 l2) : x8EvL n l1 = x8EvL n l2 := by
  induction h with
  | swap a b p q =>
    funext j k
    simp only [x8EvL, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  | add_left m1 m2 m l =>
    funext j k
    simp only [x8EvL, List.map_cons, List.sum_cons]
    show x8b (xor (m1 j) (m2 j)) * _ + _ = _
    rw [x8b_xor]
    ring
  | add_right m m1 m2 l =>
    funext j k
    simp only [x8EvL, List.map_cons, List.sum_cons]
    show _ * x8b (xor (m1 k) (m2 k)) + _ = _
    rw [x8b_xor]
    ring
  | smul_left r m m' l =>
    funext j k
    simp only [x8EvL, List.map_cons, List.sum_cons]
    show x8b (r && m j) * _ + _ = _ * x8b (r && m' k) + _
    cases r <;> simp [x8b]
  | zero_left m l =>
    funext j k
    simp only [x8EvL, List.map_cons, List.sum_cons]
    show x8b false * _ + _ = _
    simp [x8b]
  | zero_right m l =>
    funext j k
    simp only [x8EvL, List.map_cons, List.sum_cons]
    show _ * x8b false + _ = _
    simp [x8b]
  | cong_cons a _ ih =>
    funext j k
    have := congrFun (congrFun ih j) k
    simp only [x8EvL, List.map_cons, List.sum_cons] at this ⊢
    rw [this]

def x8Ev (n : ℕ) : (modTensor (x8V n) (x8V n)).carrier → Fin n → Fin n → ZMod 2 :=
  Quot.lift (x8EvL n) (x8_evl_wd n)

theorem x8_range_sum (m j k : ℕ) :
    ((List.range m).map (fun c => x8b (decide (j = c)) * x8b (decide (k = c)))).sum =
      if j = k ∧ j < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h1 : j = k
    · subst h1
      by_cases h2 : j = m
      · subst h2; simp [x8b]
      · have : j < m + 1 ↔ j < m := by omega
        simp [x8b, h2, this]
    · simp [x8b, h1]
      intro h3 h4
      omega

theorem x8_om_eval (n : ℕ) : Matrix.of (x8EvL n (x8OmL n)) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext j k
  simp only [Matrix.of_apply, x8EvL, x8OmL, List.map_map]
  have := x8_range_sum n j.val k.val
  rw [Matrix.one_apply]
  convert this using 1
  · simp [x8e, Function.comp_def]
  · simp [Fin.ext_iff, j.isLt]

theorem x8_evl_factor (n : ℕ) (l : List ((x8V n).carrier × (x8V n).carrier)) :
    ∃ A : Matrix (Fin n) (Fin l.length) (ZMod 2), ∃ B : Matrix (Fin l.length) (Fin n) (ZMod 2),
      Matrix.of (x8EvL n l) = A * B := by
  induction l with
  | nil => exact ⟨0, 0, by ext j k; simp [x8EvL]⟩
  | cons p t ih =>
    obtain ⟨A, B, hAB⟩ := ih
    refine ⟨Matrix.of (fun j m => Fin.cons (α := fun _ => ZMod 2) (x8b (p.1 j)) (fun m => A j m) m),
      Matrix.of (fun m k => Fin.cons (α := fun _ => ZMod 2) (x8b (p.2 k)) (fun m => B m k) m), ?_⟩
    ext j k
    have := congrFun (congrFun hAB j) k
    simp only [Matrix.of_apply] at this
    rw [Matrix.mul_apply]
    show _ = ∑ m : Fin (t.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [← Matrix.mul_apply, ← this]
    rfl

theorem x8_rank_le (n : ℕ) (l : List ((x8V n).carrier × (x8V n).carrier)) :
    (Matrix.of (x8EvL n l)).rank ≤ l.length := by
  obtain ⟨A, B, h⟩ := x8_evl_factor n l
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

theorem x8_not_image : ∀ t : (modTensor (invLimMod x8Sys 1) (invLimMod x8Sys 1)).carrier,
    tensorLimCmp x8Sys 1 1 t ≠ invLimComulRaw x8Sys 1 1 x8Om := by
  refine Quot.ind (fun l => ?_)
  intro h
  have h2 := congrFun (congrArg Subtype.val h) (l.length + 1)
  have h3 := congrArg (x8Ev (l.length + 1)) h2
  change x8EvL (l.length + 1) (l.map (fun p => (p.1.1 (l.length + 1), p.2.1 (l.length + 1)))) =
    x8EvL (l.length + 1) (x8OmL (l.length + 1)) at h3
  have h4 := x8_rank_le (l.length + 1)
    (l.map (fun p => (p.1.1 (l.length + 1), p.2.1 (l.length + 1))))
  rw [h3, x8_om_eval, Matrix.rank_one, Fintype.card_fin, List.length_map] at h4
  omega

theorem x8_part3 : ∃ S : CoalgInvSys f2Ring,
      (∀ i d y, ∃ x, ((S.step i).degMap d).toFun x = y) ∧
      (∃ ω : (invLimMod S 2).carrier,
        ∀ t : (modTensor (invLimMod S 1) (invLimMod S 1)).carrier,
          tensorLimCmp S 1 1 t ≠ invLimComulRaw S 1 1 ω) ∧
      (LimCoalgStruct S → False) := by
  refine ⟨x8Sys, x8_surj, ⟨x8Om, x8_not_image⟩, fun L => ?_⟩
  apply x8_not_image ((L.comul 1 1).toFun x8Om)
  exact Subtype.ext (funext fun i => L.compat_comul i 1 1 x8Om)

end OMA.S_mo_460734

theorem OMA.solution : type_of% @OMA.S_mo_460734.main :=
  ⟨OMA.S_mo_460734.x8_part1, OMA.S_mo_460734.x8_part2, OMA.S_mo_460734.x8_part3⟩
