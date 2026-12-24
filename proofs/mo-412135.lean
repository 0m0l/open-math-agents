import OMAStatements.S_mo_412135
import Mathlib

-- Problem: mo-412135
-- Upstream: https://mathoverflow.net/questions/412135
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_412135
namespace OMA.Aux_mo_412135
noncomputable section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def hom (f : OMA.S_mo_412135.AddHom A B) : A →+ B :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma ns (n : ℕ) (x : A) : nscale n x = n • x := by
  induction n with
  | zero => simp [nscale]
  | succ n ih => rw [nscale, ih, succ_nsmul]

lemma fac (n : ℕ) : fact n = n.factorial := by
  induction n <;> simp_all [fact, Nat.factorial]

variable (D : DirSys)

def tr (i j : ℕ) (h : i ≤ j) : D.A i →+ D.A j :=
  Nat.leRec (motive := fun j _ => D.A i →+ D.A j) (AddMonoidHom.id _)
    (fun k _ f => (hom (D.step k)).comp f) h

lemma ts (i j : ℕ) (h : i ≤ j) (a : D.A i) :
    tr D i (j+1) (by omega) a = hom (D.step j) (tr D i j h a) := by
  unfold tr; rw [Nat.leRec_succ _ _ h]; rfl

instance ds : DirectedSystem D.A (tr D · · ·) where
  map_self := by intros; simp [tr]
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => simp [tr]
    | succ k h ih => rw [ts D j k h, ts D i k (hij.trans h), ih]

abbrev L := DirectLimit D.A (tr D)
def inc (i : ℕ) (a : D.A i) : L D := ⟦⟨i,a⟩⟧

lemma compat {C : Type} (f : ∀ i, D.A i → C)
    (hf : ∀ i a, f (i+1) ((D.step i).toFun a) = f i a)
    (i j : ℕ) (h : i ≤ j) (a : D.A i) : f j (tr D i j h a) = f i a := by
  induction j, h using Nat.le_induction with
  | base => simp [tr]
  | succ j h ih => rw [ts D i j h]; exact (hf j _).trans ih

lemma step (i : ℕ) (a : D.A i) :
    colimMk D (i+1) ((D.step i).toFun a) = colimMk D i a := by
  symm
  apply Quot.sound
  exact ⟨1,0,rfl,rfl⟩

def lift {C : Type} (f : ∀ i, D.A i → C)
    (hf : ∀ i a, f (i+1) ((D.step i).toFun a) = f i a) : Colim D → C :=
  Quot.lift (fun p => f p.1 p.2) (by
    have e (i m : ℕ) (a : D.A i) : f (i+m) (iterStep D i m a) = f i a := by
      induction m with
      | zero => rfl
      | succ m ih => exact (hf (i+m) _).trans ih
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨m,n,h,he⟩
    change f i a = f j b
    rw [← e i m a, ← e j n b]
    exact (show ∀ {u v} (h : u = v) (x : D.A u) (y : D.A v),
      h ▸ x = y → f u x = f v y from by rintro u v rfl x y rfl; rfl) h _ _ he)

def eqv : Colim D ≃ L D where
  toFun := lift D (inc D) (by
    intro i a
    have e : inc D i a = inc D (i+1) (tr D i (i+1) (Nat.le_succ i) a) :=
      DirectLimit.eq_of_le (f := tr D) ⟨i,a⟩ _ _
    rw [ts D i i le_rfl] at e
    simpa [tr, hom] using e.symm)
  invFun := DirectLimit.lift (tr D) (colimMk D) (fun i j h x => (compat D _ (step D) i j h x).symm)
  left_inv := by rintro ⟨i,a⟩; rfl
  right_inv := by rintro ⟨i,a⟩; rfl

instance cg : AddCommGroup (Colim D) := (eqv D).addCommGroup

lemma plus (i : ℕ) (a b : D.A i) :
    colimMk D i a + colimMk D i b = colimMk D i (a+b) := by
  apply (eqv D).injective
  change (eqv D) ((eqv D).symm (inc D i a + inc D i b)) = inc D i (a+b)
  rw [Equiv.apply_symm_apply]
  exact DirectLimit.add_def (f := tr D) i a b

def mk (i : ℕ) : D.A i →+ Colim D :=
  AddMonoidHom.mk' (colimMk D i) (fun a b => (plus D i a b).symm)

lemma pair (x y : Colim D) : ∃ i a b, x = mk D i a ∧ y = mk D i b := by
  obtain ⟨i,a,b,h,g⟩ := DirectLimit.exists_eq_mk₂ (tr D) (eqv D x) (eqv D y)
  exact ⟨i,a,b,(eqv D).injective h,(eqv D).injective g⟩

lemma dies (i : ℕ) (a : D.A i) (h : mk D i a = 0) :
    ∃ (j : ℕ) (hij : i ≤ j), tr D i j hij a = 0 := by
  rw [← map_zero (mk D i)] at h
  have e : inc D i a = inc D i 0 := congrArg (eqv D) h
  obtain ⟨j,p,q,r⟩ := Quotient.exact e
  exact ⟨j,p,r.trans (map_zero _)⟩

lemma later (i j : ℕ) (h : i ≤ j) (a : D.A i) :
    mk D j (tr D i j h a) = mk D i a := compat D _ (step D) i j h a

variable (s : ℕ)
abbrev S := scaledDirSys D s
abbrev bar (i : ℕ) : D.A i →+ Colim (S D s) := mk (S D s) i

lemma bs (i : ℕ) (a : D.A i) :
    bar D s (i+1) ((i+s+1) • hom (D.step i) a) = bar D s i a := by
  rw [← ns]
  exact step (S D s) i a

lemma multiple (i d : ℕ) (hd : 1 ≤ d) :
    ∃ j, i ≤ j ∧ d ∣ j+s+1 := by
  have h := Nat.mul_le_mul_right (i+s+1) hd
  rw [one_mul] at h
  exact ⟨d*(i+s+1)-s-1, by omega, i+s+1, by omega⟩

lemma kill (i d : ℕ) (hd : 1 ≤ d) (a : D.A i) (ha : d • a = 0) :
    bar D s i a = 0 := by
  obtain ⟨j,h,c,e⟩ := multiple s i d hd
  let f : D.A i →+ D.A j := tr (S D s) i j h
  have g : bar D s j (f a) = bar D s i a := later (S D s) i j h a
  rw [← g, ← bs, e, mul_comm d, mul_smul, ← map_nsmul _ d, ← map_nsmul f, ha,
    map_zero, map_zero, smul_zero, map_zero]

lemma uniqueDiv (d : ℕ) (hd : 1 ≤ d) :
    Function.Bijective (fun x : Colim (S D s) => d • x) := by
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    have hz : d • (x-y) = 0 := by rw [smul_sub, sub_eq_zero]; exact he
    obtain ⟨i,a,_,h,_⟩ := pair (S D s) (x-y) 0
    rw [h, ← map_nsmul] at hz
    obtain ⟨j,p,q⟩ := dies _ _ _ hz
    rw [map_nsmul] at q
    rw [h, ← later _ i j p]
    exact kill D s j d hd _ q
  · intro x
    obtain ⟨i,a,_,h,_⟩ := pair (S D s) x 0
    obtain ⟨j,p,c,e⟩ := multiple s i d hd
    let b : D.A j := tr (S D s) i j p a
    refine ⟨bar D s (j+1) (c • hom (D.step j) b), ?_⟩
    change d • bar D s (j+1) _ = x
    rw [← map_nsmul, ← mul_smul, ← e, bs, h]
    exact later (S D s) i j p a

lemma coef (i j : ℕ) (p : i ≤ j) (a : D.A i) :
    ∃ c : ℕ, 0 < c ∧ tr (S D s) i j p a = c • tr D i j p a := by
  induction j, p using Nat.le_induction with
  | base => exact ⟨1, by decide, by simp [tr]; rfl⟩
  | succ j h ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨(j+s+1)*c, by positivity, ?_⟩
    erw [ts (S D s) i j h, ts D i j h, e]
    change nscale (j+s+1) (hom (D.step j) (c • tr D i j h a)) = _
    rw [ns, map_nsmul, mul_smul]

def assemble (f : ∀ i, D.A i →+ B)
    (hf : ∀ i a, f (i+1) ((D.step i).toFun a) = f i a) : Colim D →+ B :=
  AddMonoidHom.mk' (lift D (fun i => f i) hf) (by
    intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := pair D x y
    rw [← map_add]
    exact map_add (f i) a b)

lemma fs (i : ℕ) : fact (i+1+s) = (i+s+1)*fact (i+s) := by
  rw [show i+1+s = i+s+1 by omega, fact]

def phi : Colim D →+ Colim (S D s) :=
  assemble D (fun i => fact (i+s) • bar D s i) (by
    intro i a
    simp only [AddMonoidHom.smul_apply, fs]
    rw [mul_comm, mul_smul, ← map_nsmul, show (D.step i).toFun a = hom (D.step i) a from rfl, bs])

lemma ph (i : ℕ) (a : D.A i) :
    phi D s (mk D i a) = fact (i+s) • bar D s i a := rfl

lemma fp (i : ℕ) : 1 ≤ fact i := by rw [fac]; exact Nat.factorial_pos _

lemma ker (x : Colim D) : phi D s x = 0 ↔ IsTorsion x := by
  constructor
  · intro hx
    obtain ⟨i,a,_,rfl,_⟩ := pair D x 0
    rw [ph] at hx
    have hz : bar D s i a = 0 :=
      (uniqueDiv D s _ (fp (i+s))).1 (hx.trans (smul_zero _).symm)
    obtain ⟨j,p,q⟩ := dies (S D s) i a hz
    obtain ⟨c,hc,e⟩ := coef D s i j p a
    refine ⟨c,hc,?_⟩
    rw [ns, ← later D i j p, ← map_nsmul]
    exact (congrArg (mk D j) (e.symm.trans q)).trans (map_zero _)
  · rintro ⟨d,h,e⟩
    rw [ns] at e
    apply (uniqueDiv D s d h).1
    change d • phi D s x = d • (0 : Colim (S D s))
    rw [← map_nsmul, e, map_zero, smul_zero]

lemma tors (x : A) : IsTorsion x ↔ ∃ m, nscale (fact m) x = 0 := by
  constructor
  · rintro ⟨d,h,e⟩
    refine ⟨d, ?_⟩
    obtain ⟨c,hc⟩ := Nat.dvd_factorial h (le_refl d)
    rw [ns] at e
    rw [ns, fac, hc, mul_comm, mul_smul, e, smul_zero]
  · rintro ⟨m,e⟩
    exact ⟨_,fp m,e⟩

def wrap (f : A →+ B) : OMA.S_mo_412135.AddHom A B := ⟨f,map_add f⟩

variable (U : UniquelyDivisible)
lemma cancel (d : ℕ) (h : 1 ≤ d) : Function.Injective (fun x : U.V => d • x) := by
  apply Function.LeftInverse.injective (g := U.div d h)
  intro x
  exact (by rw [← ns]; exact U.div_scale d h x : U.div d h (d • x) = x)

lemma divEq (d : ℕ) (h : 1 ≤ d) (x : U.V) : d • U.div d h x = x := by
  rw [← ns]; exact U.scale_div d h x

def divide (d : ℕ) (h : 1 ≤ d) : U.V →+ U.V :=
  AddMonoidHom.mk' (U.div d h) (by
    intro x y
    apply cancel U d h
    simp only [divEq, smul_add])

def extend (f : Colim D →+ U.V) : Colim (S D s) →+ U.V :=
  assemble (S D s) (fun i => (divide U _ (fp (i+s))).comp (f.comp (mk D i))) (by
    intro i a
    apply cancel U _ (fp (i+1+s))
    change fact (i+1+s) • U.div _ _ (f (mk D (i+1) (nscale (i+s+1) ((D.step i).toFun a)))) =
      fact (i+1+s) • U.div _ _ (f (mk D i a))
    rw [divEq, fs, mul_smul, divEq, ns, map_nsmul, map_nsmul]
    exact congrArg (fun z => (i+s+1) • f z) (step D i a))

lemma extend_phi (f : Colim D →+ U.V) (x : Colim D) :
    extend D s U f (phi D s x) = f x := by
  obtain ⟨i,a,_,rfl,_⟩ := pair D x 0
  rw [ph, map_nsmul]
  exact divEq U _ (fp (i+s)) _

lemma uniq (f g : Colim (S D s) →+ U.V)
    (h : ∀ x, f (phi D s x) = g (phi D s x)) (y : Colim (S D s)) : f y = g y := by
  obtain ⟨i,a,_,rfl,_⟩ := pair (S D s) y 0
  specialize h (mk D i a)
  erw [ph D s i a, map_nsmul, map_nsmul] at h
  exact cancel U _ (fp (i+s)) h

def proj (G : Type) [AddCommGroup G] : Colim (constDirSys G) →+ G :=
  assemble _ (fun _ => AddMonoidHom.id G) (by intros; rfl)

lemma projInj : Function.Injective (proj A) := by
  intro x y he
  obtain ⟨i,a,b,rfl,rfl⟩ := pair (constDirSys A) x y
  exact congrArg (mk _ i) (show a = b from he)

lemma constant (ht : ∀ a : A, IsTorsion a → a = 0)
    (x : Colim (constDirSys A)) (h : phi (constDirSys A) s x = 0) : x = 0 := by
  obtain ⟨d,p,q⟩ := (ker _ _ _).mp h
  rw [ns] at q
  exact projInj ((ht (proj A x) ⟨d,p,by rw [ns, ← map_nsmul, q, map_zero]⟩).trans (map_zero _).symm)

lemma intns (d : ℕ) (a : ℤ) : @nscale _ intAddCommGroup d a = (d : ℤ) * a := by
  induction d with
  | zero => exact (zero_mul a).symm
  | succ d ih =>
    change @nscale _ intAddCommGroup d a + a = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]

lemma intT (a : ℤ) : @IsTorsion _ intAddCommGroup a → a = 0 := by
  rintro ⟨d,h,q⟩
  rw [intns] at q
  exact (mul_eq_zero.mp (show (d : ℤ) * a = 0 from q)).resolve_left (by omega)

lemma miss (ht : ∀ a : A, IsTorsion a → a = 0) (a : A) (ha : ∀ b : A, 2 • b ≠ a) :
    ∃ y, ∀ x, phi (constDirSys A) s x ≠ y := by
  let z := mk (constDirSys A) 0 a
  obtain ⟨y,hy⟩ := (uniqueDiv (constDirSys A) s 2 (by decide)).2 (phi _ s z)
  refine ⟨y, ?_⟩
  intro x hx
  subst y
  have e : (2 : ℕ) • x - z = 0 := by
    apply constant s ht
    rw [map_sub, map_nsmul, sub_eq_zero]
    exact hy
  apply ha (proj A x)
  rw [← map_nsmul, sub_eq_zero.mp e]
  rfl

instance mg (m : ℕ) : AddCommGroup (ModGroup m) := modAddCommGroup m

lemma val (m d : ℕ) (a : ModGroup m) : (nscale d a).val = (d*a.val) % (m+1) := by
  induction d with
  | zero => change 0 = _; simp
  | succ d ih =>
    change ((nscale d a).val + a.val) % (m+1) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

def unitM (m : ℕ) (h : 0 < m) : ModGroup m := ⟨1,by omega⟩

lemma nz (m d : ℕ) (h : 0 < m) (p : 0 < d) (q : d ≤ m) :
    nscale d (mk (constDirSys (ModGroup m)) 0 (unitM m h)) ≠ 0 := by
  intro he
  rw [ns] at he
  have e := congrArg (proj (ModGroup m)) he
  rw [map_nsmul, map_zero, ← ns] at e
  have t := congrArg (fun x : ModGroup m => x.val) e
  change (nscale d (unitM m h)).val = 0 at t
  rw [val, show (unitM m h).val = 1 from rfl, mul_one, Nat.mod_eq_of_lt (by omega)] at t
  omega

lemma trivialM (m : ℕ) (y : Colim (S (constDirSys (ModGroup m)) s)) : y = 0 := by
  obtain ⟨i,a,_,rfl,_⟩ := pair _ y 0
  apply kill (constDirSys (ModGroup m)) s i (m+1) (by omega)
  change (m+1) • (show ModGroup m from a) = (0 : ModGroup m)
  rw [← ns]
  apply Fin.ext
  change (nscale (m+1) (show ModGroup m from a)).val = 0
  rw [val, Nat.mul_mod_right]

lemma coord (F : ℕ → Type) (g : ∀ i, AddCommGroup (F i)) (u : ∀ i, F i) (d i : ℕ) :
    (@nscale _ (piAddCommGroup F g) d u) i = @nscale _ (g i) d (u i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg (fun z => (g i).add z (u i)) ih

lemma action (i : ℕ) (a : D.A i) :
    (wrap (phi D s)).toFun (colimMk D i a) =
      colimMk (S D s) i (nscale (fact (i+s)) a) := by
  change phi D s (mk D i a) = bar D s i (nscale (fact (i+s)) a)
  rw [ns]
  exact (map_nsmul (bar D s i) _ _).symm

end
end OMA.Aux_mo_412135

open OMA.Aux_mo_412135

theorem OMA.solution : type_of% @OMA.S_mo_412135.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro T E
    refine ⟨⟨fun n => OMA.S_mo_412135.AddHom.scale (fact n)
      (OMA.S_mo_412135.AddHom.id (E.E n)), ?_⟩, fun _ _ => rfl⟩
    intro n x
    erw [T.map_scale (E.grp n) (E.grp n), T.map_id]
    change nscale (n+1) (hom (E.σ n) (nscale (fact n) x)) =
      nscale (fact (n+1)) (hom (E.σ n) x)
    rw [fact, ns, ns, ns, map_nsmul, mul_smul]
  · intro D s
    refine ⟨cg D, cg (S D s), wrap (phi D s), plus D, plus (S D s), action D s,
      ?_, ?_, fun x => ⟨ker D s x, tors x⟩⟩
    · intro d hd
      simp only [ns]
      exact uniqueDiv D s d hd
    · intro U f
      exact ⟨⟨wrap (extend D s U (hom f)), extend_phi D s U (hom f)⟩,
        fun g h => uniq D s U (hom g) (hom h)⟩
  · intro s
    let _ := intAddCommGroup
    let D := constDirSys Int
    refine ⟨cg D, cg (S D s), wrap (phi D s), action D s, ?_, ?_⟩
    · intro x y he
      apply sub_eq_zero.mp
      apply constant s intT
      rw [map_sub, sub_eq_zero]
      exact he
    · apply miss s intT 1
      intro b h
      change @nscale _ intAddCommGroup 2 b = 1 at h
      rw [intns] at h
      omega
  · intro n s
    let D := constDirSys (ModGroup (fact n))
    have h := fp n
    refine ⟨cg D, cg (S D s), trivialM s _, mk D 0 (unitM _ h), ?_, nz _ _ h h le_rfl⟩
    intro e
    have q := nz (fact n) (fact n) h h le_rfl
    apply q
    rw [ns, e]
    exact smul_zero _
  · let D := fun r => constDirSys (ModGroup (r+1))
    refine ⟨fun r => cg (D r), fun r => cg (S (D r) 0), fun r => wrap (phi (D r) 0),
      fun r => action (D r) 0, fun r _ => trivialM 0 (r+1) _,
      fun r => mk (D r) 0 (unitM (r+1) (by omega)), ?_⟩
    rintro ⟨d,h,e⟩
    apply nz (d+1) d (by omega) h (by omega)
    exact (coord (fun r => Colim (D r)) (fun r => cg (D r))
      (fun r => mk (D r) 0 (unitM (r+1) (by omega))) d d).symm.trans
      (congrFun e d)
