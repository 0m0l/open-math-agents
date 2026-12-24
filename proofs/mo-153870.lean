import OMAStatements.S_mo_153870

-- Problem: mo-153870
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The shift A moves the first letter. B acts recursively at 0 and shifts at 4^n.

open OMA.S_mo_153870
namespace Tower
noncomputable section
abbrev X := List ℤ
abbrev T := X ≃o X

@[simp] theorem tmul (a b : T) (x : X) : (a*b) x = a (b x) := rfl
@[simp] theorem tone (x : X) : (1 : T) x = x := rfl

def layer (k : ℤ) (f : ℤ → X → X) : X → X
  | [] => []
  | i::l => (i+k)::f i l

theorem layerMono (k : ℤ) (f : ℤ → X → X) (h : ∀ i, StrictMono (f i)) :
    StrictMono (layer k f) := by
  intro x y hxy
  change List.Lex (· < ·) x y at hxy
  cases hxy with
  | nil => exact List.Lex.nil
  | rel e => exact List.Lex.rel (add_lt_add_left e _)
  | cons e => exact List.Lex.cons (h _ e)

def W (k : ℤ) (f : ℤ → T) : T :=
  StrictMono.orderIsoOfSurjective _ (layerMono k _ (fun i => (f i).strictMono)) (by
    rintro (_|⟨i,x⟩)
    · exact ⟨[],rfl⟩
    · exact ⟨(i-k)::(f (i-k)).symm x, by simp [layer]⟩)

@[simp] theorem wn (k : ℤ) (f : ℤ → T) : W k f [] = [] := rfl
@[simp] theorem wc (k : ℤ) (f : ℤ → T) (i : ℤ) (x : X) :
    W k f (i::x) = (i+k)::f i x := rfl

def A := W 1 fun _ => 1
def d (n : ℕ) : ℤ := 4^n
theorem dp (n : ℕ) : 0 < d n := by unfold d; positivity

def b (n : ℕ) : X → X
  | [] => []
  | i::l => i::(if i = 0 then b (n+1) l else if i = d n then A l else l)

theorem bm (n : ℕ) : StrictMono (b n) := by
  intro x y h
  change List.Lex (· < ·) x y at h
  induction h generalizing n with
  | nil => exact List.Lex.nil
  | rel e => exact List.Lex.rel e
  | cons e ih =>
    simp only [b]
    apply List.Lex.cons
    split
    · exact ih _
    · split
      · exact A.strictMono e
      · exact e

def B (n : ℕ) : T := StrictMono.orderIsoOfSurjective _ (bm n) (by
  intro x
  induction x generalizing n with
  | nil => exact ⟨[],rfl⟩
  | cons i x ih =>
    obtain ⟨y,hy⟩ := ih (n+1)
    by_cases e : i = 0
    · exact ⟨i::y, by simp [b,e,hy]⟩
    by_cases u : i = d n
    · exact ⟨i::A.symm x, by simp [b,if_neg e,if_pos u]⟩
    exact ⟨i::x, by simp [b,e,u]⟩)

def lamps (n : ℕ) (i : ℤ) : T := if i = 0 then B (n+1) else if i = d n then A else 1
theorem beq (n : ℕ) : B n = W 0 (lamps n) := by
  apply OrderIso.ext
  funext x
  change b n x = _
  cases x <;> simp [b,lamps] <;> split_ifs <;> rfl



theorem wmul (k l : ℤ) (f g : ℤ → T) :
    W k f * W l g = W (l+k) (fun i => f (i+l) * g i) := by
  apply OrderIso.ext
  funext x
  cases x <;> simp [add_assoc]

theorem winv (k : ℤ) (f : ℤ → T) :
    (W k f)⁻¹ = W (-k) (fun i => (f (i-k))⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  apply OrderIso.ext
  funext x
  cases x <;> simp [sub_eq_add_neg, show ∀ (g : T) x, g (g⁻¹ x) = x from
    fun g x => g.apply_symm_apply x]

inductive Gen (n : ℕ) : T → Prop
  | a : Gen n A
  | b : Gen n (B n)
  | unit : Gen n 1
  | mul {x y} : Gen n x → Gen n y → Gen n (x*y)
  | inv {x} : Gen n x → Gen n x⁻¹

theorem decomp {n : ℕ} {x : T} (h : Gen n x) :
    ∃ k f, x = W k f ∧ ∀ i, Gen (n+1) (f i) := by
  induction h with
  | a => exact ⟨_,_,rfl,fun _ => .unit⟩
  | b =>
    refine ⟨_,_,beq _,?_⟩
    intro i
    unfold lamps
    split_ifs
    · exact .b
    · exact .a
    · exact .unit
  | unit =>
    refine ⟨0,fun _ => 1,?_,fun _ => .unit⟩
    apply OrderIso.ext
    funext x
    cases x <;> simp
  | mul _ _ h j =>
    obtain ⟨k,f,rfl,hf⟩ := h
    obtain ⟨l,g,rfl,hg⟩ := j
    exact ⟨_,_,wmul _ _ _ _,fun i => .mul (hf _) (hg _)⟩
  | inv _ h =>
    obtain ⟨k,f,rfl,hf⟩ := h
    exact ⟨_,_,winv _ _,fun i => .inv (hf _)⟩


variable {H K : Type} [Group H] [Group K] {n : ℕ}

-- A link exhibits a section mapping onto the two generators at level n.
structure Link (H : Type) [Group H] (n : ℕ) where
  r : H → T → Prop
  one : r 1 1
  mul : ∀ {a b x y}, r a x → r b y → r (a*b) (x*y)
  inv : ∀ {a x}, r a x → r a⁻¹ x⁻¹
  ker : ∀ {x}, r 1 x → x = 1
  gen : ∀ {a x}, r a x → Gen n x
  a : ∃ a, r a A
  b : ∃ b, r b (B n)

def Safe (H : Type) [Group H] := ∀ n, Link H n → False

def Link.pull (R : Link H n) (p : K →* H) (ha : ∃ a, R.r (p a) A)
    (hb : ∃ a, R.r (p a) (B n)) : Link K n where
  r a x := R.r (p a) x
  one := by rw [map_one]; exact R.one
  mul h j := by rw [map_mul]; exact R.mul h j
  inv h := by rw [map_inv]; exact R.inv h
  ker h := R.ker (by simpa only [map_one] using h)
  gen h := R.gen h
  a := ha
  b := hb

def Link.push (R : Link H n) (p : H →* K)
    (h : ∀ {a x}, R.r a x → p a = 1 → x = 1) : Link K n where
  r b x := ∃ a, R.r a x ∧ p a = b
  one := ⟨_,R.one,map_one p⟩
  mul := by
    rintro _ _ _ _ ⟨a,i,rfl⟩ ⟨b,j,rfl⟩
    exact ⟨_,R.mul i j,map_mul p _ _⟩
  inv := by
    rintro _ _ ⟨a,i,rfl⟩
    exact ⟨_,R.inv i,map_inv p _⟩
  ker := by rintro _ ⟨a,i,j⟩; exact h i j
  gen := by rintro _ _ ⟨a,i,_⟩; exact R.gen i
  a := R.a.elim fun a i => ⟨_,_,i,rfl⟩
  b := R.b.elim fun a i => ⟨_,_,i,rfl⟩


def Sec (i : ℤ) (x y : T) := ∀ l : X, x (i::l) = i::y l

theorem Sec.inv {i : ℤ} {x y : T} (h : Sec i x y) : Sec i x⁻¹ y⁻¹ := by
  intro l
  apply x.injective
  rw [h]
  exact (x.apply_symm_apply _).trans (congrArg (List.cons i) (y.apply_symm_apply l)).symm

theorem Sec.gen {i : ℤ} {x y : T} (s : Sec i x y) (g : Gen n x) : Gen (n+1) y := by
  obtain ⟨k,f,rfl,h⟩ := decomp g
  have e : f i = y := OrderIso.ext (funext fun l => (List.cons.inj (s l)).2)
  exact e ▸ h i

theorem Link.shift (R : Link H n) (i : ℤ) :
    ∃ a, R.r a (W i fun _ => 1) := by
  obtain ⟨a,ha⟩ := R.a
  have aux (m : ℕ) : ∃ u, R.r u (W m fun _ => 1) := by
    induction m with
    | zero =>
      have e : W 0 (fun _ => 1) = 1 := by
        apply OrderIso.ext
        funext l
        cases l <;> simp
      exact ⟨1, by simpa [e] using R.one⟩
    | succ m h =>
      obtain ⟨u,hu⟩ := h
      exact ⟨_,by simpa [A,wmul] using R.mul ha hu⟩
  by_cases h : 0 ≤ i
  · simpa [Int.toNat_of_nonneg h] using aux i.toNat
  obtain ⟨a',ha'⟩ := aux (-i).toNat
  exact ⟨_,by simpa [winv,Int.toNat_of_nonneg (show 0 ≤ -i by omega)] using R.inv ha'⟩

theorem Link.lamp (R : Link H n) (i : ℤ) :
    ∃ a, R.r a (W 0 fun j => lamps n (j+i)) := by
  obtain ⟨u,hu⟩ := R.shift i
  obtain ⟨v,hv⟩ := R.b
  rw [beq] at hv
  exact ⟨_, by simpa [wmul,winv] using R.mul (R.inv hu) (R.mul hv hu)⟩

def Link.down (R : Link H n) (i : ℤ) : Link H (n+1) where
  r a y := ∃ x, R.r a x ∧ Sec i x y
  one := ⟨_,R.one,fun _ => rfl⟩
  mul := by
    rintro _ _ _ _ ⟨x,h,s⟩ ⟨y,j,t⟩
    exact ⟨_,R.mul h j,fun l => by rw [tmul,t,s,tmul]⟩
  inv := by rintro _ _ ⟨x,h,s⟩; exact ⟨_,R.inv h,s.inv⟩
  ker := by
    rintro y ⟨x,h,s⟩
    rw [R.ker h] at s
    exact OrderIso.ext (funext fun l => (List.cons.inj (s l)).2.symm)
  gen := by rintro _ _ ⟨x,h,s⟩; exact s.gen (R.gen h)
  a := by
    obtain ⟨a,h⟩ := R.lamp (d n-i)
    exact ⟨_,_,h,fun l => by simp [lamps,(dp n).ne']⟩
  b := by
    obtain ⟨a,h⟩ := R.lamp (-i)
    exact ⟨_,_,h,fun l => by simp [lamps]⟩


theorem Link.hit (R : Link H n) (N : Subgroup H) [N.Normal]
    {a : H} (ha : a ∈ N) {k : ℤ} {f : ℤ → T} (h : R.r a (W k f))
    (i : ℤ) (u : k+i ≠ 0) (v : k+i ≠ d n) :
    ∃ b : N, (R.down 0).r b.val (lamps n i) := by
  obtain ⟨b,hb⟩ := R.lamp i
  have hm := N.mul_mem (N.inv_mem ha) (Subgroup.Normal.conj_mem (inferInstance : N.Normal)
    a ha b⁻¹)
  refine ⟨⟨a⁻¹ * (b⁻¹ * (a*b)), by simpa [mul_assoc] using hm⟩, _,
    R.mul (R.inv h) (R.mul (R.inv hb) (R.mul h hb)),?_⟩
  intro l
  rw [winv,winv]
  simp [show lamps n (k+i) = 1 by simp [lamps,u,v],
    show ∀ (g : T) x, g⁻¹ (g x) = x from fun g x => g.symm_apply_apply x]

theorem Link.escape (R : Link H n) (N : Subgroup H) [N.Normal] (sn : Safe N)
    {a : H} (ha : a ∈ N) {k : ℤ} (hk : k ≠ 0) {f : ℤ → T} (h : R.r a (W k f)) :
    False := by
  have aux {a : H} (ha : a ∈ N) {k : ℤ} {f : ℤ → T} (h : R.r a (W k f))
      (u : k ≠ 0) (v : k ≠ d n) (w : k ≠ -d n) : False := by
    have ha' := R.hit N ha h (d n) (by omega) (by omega)
    have hb' := R.hit N ha h 0 (by omega) (by omega)
    rw [show lamps n (d n) = A by simp [lamps,(dp n).ne']] at ha'
    rw [show lamps n 0 = B (n+1) by simp [lamps]] at hb'
    exact sn _ ((R.down 0).pull N.subtype ha' hb')
  by_cases h' : k = d n ∨ k = -d n
  · have h2 := R.mul h h
    rw [wmul] at h2
    exact aux (N.mul_mem ha ha) h2 (by omega) (by omega) (by omega)
  exact aux ha h hk (by omega) (by omega)

theorem Link.kill (N : Subgroup H) [N.Normal] (sn : Safe N) {a : H} (ha : a ∈ N)
    (R : Link H n) {x : T} (h : R.r a x) (l : X) : x l = l := by
  induction l generalizing n x with
  | nil =>
    obtain ⟨k,f,rfl,_⟩ := decomp (R.gen h)
    rfl
  | cons i l ih =>
    obtain ⟨k,f,rfl,_⟩ := decomp (R.gen h)
    by_cases e : k = 0
    · subst k
      have he : (R.down i).r a (f i) := ⟨_,h,fun t => by simp⟩
      simp [ih _ he]
    exact (R.escape N sn ha e h).elim


open scoped Classical in
theorem Link.grow (R : Link H n) {a b : H} (ha : R.r a A) (hb : R.r b (B n))
    (m : ℕ) : ∃ F : Finset H, F.card = 2^m ∧ F ⊆ wordBall {a,a*b} m ∧
      ∀ u ∈ F, ∃ x, R.r u x ∧ ∀ i : ℤ, d n < i → ∀ j : ℤ, x [i,j] = [i+m,j] := by
  classical
  induction m with
  | zero =>
    exact ⟨{1},by simp,by simp [wordBall],by
      simp only [Finset.mem_singleton,forall_eq]
      exact ⟨_,R.one,by simp⟩⟩
  | succ m ih =>
    obtain ⟨F,c,s,h⟩ := ih
    let U (z : H) := F.image (· * z)
    refine ⟨U a ∪ U (a*b),?_,?_,?_⟩
    · have dis : Disjoint (U a) (U (a*b)) := by
        rw [Finset.disjoint_left]
        intro t ht jt
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨v,hv,e⟩ := Finset.mem_image.mp jt
        obtain ⟨x,hx,sx⟩ := h _ hu
        obtain ⟨y,hy,sy⟩ := h _ hv
        have q := R.mul hy (R.mul ha hb)
        rw [e] at q
        have r := R.mul (R.inv (R.mul hx ha)) q
        rw [inv_mul_cancel] at r
        have w := congrArg (fun g : T => g [d n,0]) (inv_mul_eq_one.mp (R.ker r))
        have u1 := sx (d n+1) (by omega)
        have v1 := sy (d n+1) (by omega)
        simp [beq,A,lamps,(dp n).ne',u1,v1] at w
      have cardU (z : H) : (U z).card = 2^m :=
        (Finset.card_image_of_injective _ (mul_left_injective z)).trans c
      rw [Finset.card_union_of_disjoint dis,cardU,cardU,pow_succ,mul_two]
    · intro t ht
      rw [wordBall]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      rcases Finset.mem_union.mp ht with u|u <;>
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp u
      · exact ⟨v,s hv,Finset.mem_image.mpr ⟨a,by simp,rfl⟩⟩
      · exact ⟨v,s hv,Finset.mem_image.mpr ⟨a*b,by simp,rfl⟩⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with u|u <;>
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp u <;>
        obtain ⟨x,hx,sx⟩ := h _ hv
      · refine ⟨_,R.mul hx ha,fun i hi j => ?_⟩
        simp [A,sx (i+1) (by omega : d n < i+1)]
        omega
      · refine ⟨_,R.mul hx (R.mul ha hb),fun i hi j => ?_⟩
        have := dp n
        simp [beq,lamps,show i ≠ 0 by omega,hi.ne',A,sx (i+1) (by omega : d n < i+1)]
        omega

theorem safeGrowth (h : HasSubexponentialGrowth H) : Safe H := by
  classical
  intro n R
  obtain ⟨a,ha⟩ := R.a
  obtain ⟨b,hb⟩ := R.b
  obtain ⟨N,hN⟩ := h {a,a*b} (1/2) (by norm_num)
  obtain ⟨F,c,s,_⟩ := R.grow ha hb (N+1)
  have hl := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card s)
  rw [c,Nat.cast_pow,Nat.cast_ofNat] at hl
  exact (not_lt_of_ge (hl.trans (hN _ (by omega))))
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))

theorem safeSEA (h : IsSubexpAmenable H) : Safe H := by
  apply h Safe
  · exact fun _ _ => safeGrowth
  · rintro H K _ _ ⟨e⟩ s n R
    exact s n (R.push e.symm.toMonoidHom (by
      intro a x r i
      have : a = 1 := e.symm.injective (i.trans (map_one e.symm).symm)
      subst a
      exact R.ker r))
  · intro H _ s K n R
    exact s n (R.push K.subtype (by
      intro a x r i
      have : a = 1 := Subtype.ext i
      subst a
      exact R.ker r))
  · intro H _ s N _ n R
    have lift {x} (h : ∃ a, R.r a x) : ∃ a, R.r (QuotientGroup.mk' N a) x := by
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N a
      exact ⟨b,ha⟩
    exact s n (R.pull _ (lift R.a) (lift R.b))
  · intro H _ N _ sn sq n R
    exact sq n (R.push (QuotientGroup.mk' N) (by
      intro a x r e
      exact OrderIso.ext (funext (Link.kill N sn (QuotientGroup.eq_one_iff a |>.mp e) R r))))
  · intro H _ D _ dir s cover n R
    obtain ⟨a,ha⟩ := R.a
    obtain ⟨b,hb⟩ := R.b
    obtain ⟨I,i,ai⟩ := cover a
    obtain ⟨J,j,bj⟩ := cover b
    obtain ⟨L,l,u,v⟩ := dir I i J j
    exact s L l n (R.pull L.subtype ⟨⟨_,u ai⟩,ha⟩ ⟨⟨_,v bj⟩,hb⟩)

def G (n : ℕ) : Subgroup T where
  carrier := {x | Gen n x}
  one_mem' := .unit
  mul_mem' := .mul
  inv_mem' := .inv

theorem obstruction (n : ℕ) : ¬ IsSubexpAmenable (G n) := by
  intro h
  exact safeSEA h n {
    r := fun a x => a.val = x
    one := rfl
    mul := by rintro _ _ _ _ rfl rfl; rfl
    inv := by rintro _ _ rfl; rfl
    ker := fun e => e.symm
    gen := by rintro a _ rfl; exact a.property
    a := ⟨⟨_,Gen.a⟩,rfl⟩
    b := ⟨⟨_,Gen.b⟩,rfl⟩ }


abbrev Q := ℚ ≃o ℚ
def cut (f : Q) (x : ℝ) := sSup {y : ℝ | ∃ p : ℚ, ↑p < x ∧ y = ↑(f p)}
theorem cut_lt (f : Q) (x : ℝ) (q : ℚ) : ↑q < cut f x ↔ ↑(f.symm q) < x := by
  obtain ⟨a,ha⟩ := exists_rat_gt x
  obtain ⟨b,hb⟩ := exists_rat_lt x
  unfold cut
  rw [lt_csSup_iff]
  · constructor
    · rintro ⟨y,⟨p,hp,rfl⟩,e⟩
      exact lt_trans (Rat.cast_lt.mpr (f.symm_apply_lt.mpr (Rat.cast_lt.mp e))) hp
    · intro e
      obtain ⟨p,hp,t⟩ := exists_rat_btwn e
      exact ⟨_,⟨p,t,rfl⟩,Rat.cast_lt.mpr (f.symm_apply_lt.mp (Rat.cast_lt.mp hp))⟩
  · refine ⟨↑(f a),?_⟩
    rintro y ⟨p,hp,rfl⟩
    exact (Rat.cast_lt.mpr (f.strictMono (Rat.cast_lt.mp (hp.trans ha)))).le
  · exact ⟨_,b,hb,rfl⟩

theorem ratExt {x y : ℝ} (h : ∀ q : ℚ, ↑q < x ↔ ↑q < y) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · obtain ⟨q,a,b⟩ := exists_rat_btwn e
    exact (a.not_ge ((h q).mpr b).le).elim
  · exact e
  · obtain ⟨q,a,b⟩ := exists_rat_btwn e
    exact (a.not_ge ((h q).mp b).le).elim

def extend (f : Q) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (cut f) (by
    intro x y e
    obtain ⟨q,a,b⟩ := exists_rat_btwn e
    have hx : ¬ ↑(f q) < cut f x := by simpa [cut_lt] using a.not_gt
    have hy : ↑(f q) < cut f y := by simpa [cut_lt] using b
    exact lt_of_le_of_lt (le_of_not_gt hx) hy) (by
    intro x
    exact ⟨cut f.symm x,ratExt fun q => by simp [cut_lt]⟩)

def extQ : Q →* (ℝ ≃o ℝ) where
  toFun := extend
  map_one' := by
    apply OrderIso.ext
    funext x
    exact ratExt (fun q => (cut_lt 1 x q))
  map_mul' f g := by
    apply OrderIso.ext
    funext x
    change cut (f*g) x = cut f (cut g x)
    exact ratExt (fun q => by rw [cut_lt,cut_lt,cut_lt]; rfl)

theorem extQinj : Function.Injective extQ := by
  intro f g h
  have aux (u : Q) (q : ℚ) : extQ u ↑q = ↑(u q) := by
    change cut u ↑q = _
    exact ratExt fun p => by rw [cut_lt,Rat.cast_lt,Rat.cast_lt,u.symm_apply_lt]
  exact OrderIso.ext (funext fun q => Rat.cast_injective (α := ℝ)
    (by rw [← aux,← aux,h]))

abbrev Y := X ×ₗ ℚ
def thicken (g : T) : Y ≃o Y :=
  StrictMono.orderIsoOfSurjective (fun x => toLex (g (ofLex x).1,(ofLex x).2))
    (by
      intro x y e
      simpa [Prod.Lex.lt_iff] using e)
    (by
      intro x
      exact ⟨toLex (g.symm (ofLex x).1,(ofLex x).2),by simp⟩)

theorem faithful (S : Subgroup T) : ActsFaithfullyOnRealLine S := by
  letI : Countable Y := Function.Injective.countable (show Function.Injective (ofLex : Y → X × ℚ) from ofLex.injective)
  obtain ⟨e⟩ := Order.iso_of_countable_dense Y ℚ
  let p : T →* Q := {
    toFun := fun g => e.symm.trans ((thicken g).trans e)
    map_one' := by
      apply OrderIso.ext
      funext x
      change e (e.symm x) = x
      exact e.apply_symm_apply _
    map_mul' := by
      intro g h
      apply OrderIso.ext
      funext x
      change e (thicken g (thicken h (e.symm x))) =
        e (thicken g (e.symm (e (thicken h (e.symm x)))))
      rw [e.symm_apply_apply] }
  refine ⟨extQ.comp (p.comp S.subtype),?_⟩
  suffices hp : Function.Injective p from fun _ _ he => Subtype.ext (hp (extQinj he))
  intro g h eq
  apply OrderIso.ext
  funext x
  have u := congrArg (fun f : Q => f (e (toLex (x,0)))) eq
  change e (thicken g (e.symm (e _))) = e (thicken h (e.symm (e _))) at u
  rw [e.symm_apply_apply] at u
  exact congrArg (fun a : Y => (ofLex a).1) (e.injective u)



-- Finite averaging, with quantitative control of translation errors.
structure Avg (α : Type) where
  E : (α → ℝ) → ℝ
  lin : ∀ f g a b, E (fun x => a * f x + b * g x) = a * E f + b * E g
  const : ∀ c, E (fun _ => c) = c
  mono : ∀ f g, (∀ x, f x ≤ g x) → E f ≤ E g

variable {α β γ : Type}

theorem Avg.bound (μ : Avg α) {f : α → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |μ.E f| ≤ C := by
  apply abs_le.mpr
  constructor
  · exact (μ.const (-C)).symm.le.trans (μ.mono _ _ fun x => (abs_le.mp (h x)).1)
  · exact (μ.mono f (fun _ => C) fun x => (abs_le.mp (h x)).2).trans (μ.const C).le

theorem Avg.diff (μ : Avg α) (f g : α → ℝ) {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) :
    |μ.E f - μ.E g| ≤ C := by
  have e : μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
    simpa [sub_eq_add_neg] using μ.lin f g 1 (-1)
  rw [← e]
  exact μ.bound h

def Avg.pair (μ : Avg α) (ν : Avg β) (p : α → β → γ) : Avg γ where
  E f := μ.E fun x => ν.E fun y => f (p x y)
  lin f g a b := by simp only [Avg.lin]
  const c := by simp only [Avg.const]
  mono f g h := μ.mono _ _ fun x => ν.mono _ _ fun y => h _

def Avg.pt (x : α) : Avg α where
  E f := f x
  lin _ _ _ _ := rfl
  const _ := rfl
  mono _ _ h := h x

def uniform (L : ℕ) (hL : 0 < L) : Avg ℕ where
  E f := (∑ i ∈ Finset.range L, f i) / L
  lin f g a b := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  const c := by
    have u : (L : ℝ) ≠ 0 := by positivity
    simp [mul_comm c, u]
  mono f g h := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

def Near (μ : Avg α) (u : α → α) (ε : ℝ) :=
  ∀ (f : α → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → |μ.E (fun x => f (u x)) - μ.E f| ≤ ε * C

theorem interval (L : ℕ) (hL : 0 < L) : Near (uniform L hL) Nat.succ (2 / L) := by
  intro f C h
  change |(∑ i ∈ Finset.range L, f (i+1)) / (L:ℝ) - (∑ i ∈ Finset.range L, f i) / L| ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub, abs_div, abs_of_pos
    (show (0:ℝ) < L by positivity), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [h L,h 0])


theorem Near.outer {μ : Avg α} {u : α → α} {ε : ℝ} (h : Near μ u ε)
    (ν : Avg β) (p : α → β → γ) (v : γ → γ) (e : ∀ x y, v (p x y) = p (u x) y) :
    Near (μ.pair ν p) v ε := by
  intro f C hf
  simp only [Avg.pair,e]
  exact h (fun x => ν.E fun y => f (p x y)) C fun x => ν.bound fun y => hf _

theorem Near.inner {ν : Avg β} {u : β → β} {ε : ℝ} (h : Near ν u ε)
    (μ : Avg α) (p : α → β → γ) (v : γ → γ) (e : ∀ x y, v (p x y) = p x (u y)) :
    Near (μ.pair ν p) v ε := by
  intro f C hf
  simp only [Avg.pair,e]
  apply μ.diff
  exact fun x => h (fun y => f (p x y)) C fun y => hf _

variable {D : Type} [Group D]

def bump (i : ℤ) (g : D) (x : ℤ → D) := Function.update x i (g * x i)

theorem coordinates (s : Finset ℤ) (μ : ℤ → Avg D) :
    ∃ ν : Avg (ℤ → D), ∀ i ∈ s, ∀ g : D, ∀ ε,
      Near (μ i) (g * ·) ε → Near ν (bump i g) ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Avg.pt 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ν,hν⟩ := ih
    refine ⟨(μ i).pair ν (fun y x => Function.update x i y),?_⟩
    intro j hj g ε h
    rcases Finset.mem_insert.mp hj with rfl|hj
    · apply h.outer
      intro y x
      simp [bump]
    · have ne : j ≠ i := by rintro rfl; contradiction
      apply (hν j hj g ε h).inner
      intro y x
      funext k
      by_cases h1 : k = i
      · simp [h1,bump,ne.symm]
      by_cases h2 : k = j
      · simp [h2,bump,ne]
      simp [bump,h1,h2]

def cycleAvg (g : D) (L : ℕ) (hL : 0 < L) : Avg D :=
  (uniform L hL).pair (Avg.pt ()) (fun k _ => g ^ k)

theorem cycleNear (g : D) (L : ℕ) (hL : 0 < L) :
    Near (cycleAvg g L hL) (g * ·) (2 / L) :=
  (interval L hL).outer _ _ _ (fun k _ => (pow_succ' g k).symm)

theorem Near.comp {μ : Avg α} {u v : α → α} {a b : ℝ}
    (h : Near μ u a) (k : Near μ v b) : Near μ (u ∘ v) (a+b) := by
  intro f C hf
  rw [add_mul, add_comm]
  exact (abs_sub_le _ (μ.E (fun x => f (u x))) _).trans
    (add_le_add (k (fun x => f (u x)) C fun _ => hf _) (h f C hf))


def leftSites (L : ℕ) := (Finset.range L).image (fun k : ℕ => -(k : ℤ))
def rightSites (n L : ℕ) := (Finset.range L).image (fun k : ℕ => d n - (k : ℤ))

theorem B_action (n : ℕ) (k : ℕ) (x : ℤ → T) :
    B n * W k x = W k ((bump (-(k:ℤ)) (B (n+1)) ∘ bump (d n - k) A) x) := by
  rw [beq,wmul,add_zero]
  congr 1
  funext i
  have h := dp n
  by_cases p : i + k = 0
  · simp [lamps,p,bump,show i = -(k:ℤ) by omega,show -(k:ℤ) ≠ d n - k by omega]
  by_cases q : i + k = d n
  · simp [lamps,p,q,bump,show i ≠ -(k:ℤ) by omega,show i = d n - k by omega,h.ne']
  simp [lamps,p,q,bump,show i ≠ -(k:ℤ) by omega,show i ≠ d n - k by omega]

def Good (n L : ℕ) :=
  ∃ μ : Avg T, Near μ (A * ·) (2 / L) ∧ Near μ (B n * ·) (2 / L)

-- Each k in the root interval involves two sites. Each spends half of the budget.
theorem combine (n L : ℕ) (hL : 0 < L) (μ : ℤ → Avg T)
    (hb : ∀ i ∈ leftSites L, Near (μ i) (B (n+1) * ·) (2 / ((2*L:ℕ):ℝ)))
    (ha : ∀ i ∈ rightSites n L, Near (μ i) (A * ·) (2 / ((2*L:ℕ):ℝ))) :
    Good n L := by
  obtain ⟨ν,hν⟩ := coordinates (leftSites L ∪ rightSites n L) μ
  refine ⟨(uniform L hL).pair ν (fun k x => W k x),?_,?_⟩
  · apply (interval L hL).outer
    intro k x
    simp [A,wmul]
  intro f C hf
  change |(uniform L hL).E (fun k => ν.E fun x => f (B n * W k x)) -
    (uniform L hL).E (fun k => ν.E fun x => f (W k x))| ≤ _
  have aux (k : ℕ) (hk : k ∈ Finset.range L) :
      |ν.E (fun x => f (B n * W k x)) - ν.E (fun x => f (W k x))| ≤ 2 / L * C := by
    have u : -(k:ℤ) ∈ leftSites L := Finset.mem_image_of_mem _ hk
    have v : d n - k ∈ rightSites n L := Finset.mem_image_of_mem _ hk
    have z := (hν _ (Finset.mem_union_left _ u) _ _ (hb _ u)).comp
      (hν _ (Finset.mem_union_right _ v) _ _ (ha _ v))
    rw [show 2 / ((2*L:ℕ):ℝ) + 2 / ((2*L:ℕ):ℝ) = 2 / L by push_cast; ring] at z
    simp only [B_action]
    exact z (fun x => f (W k x)) C (fun x => hf _)
  simp only [uniform, ← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < L)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum aux).trans ?_)
  simp [mul_comm]


-- At separation the sites for the two kinds of shifts are disjoint.
-- A cyclic average at each site terminates the recursion.
theorem cutoff (n L : ℕ) (hL : 0 < L) (sep : (L:ℤ) ≤ d n) : Good n L := by
  have h2 : 0 < 2*L := by omega
  apply combine n L hL (fun i => cycleAvg (if i ∈ leftSites L then B (n+1) else A) (2*L) h2)
  · intro i hi
    rw [if_pos hi]
    exact cycleNear _ _ _
  · intro i hi
    have hn : i ∉ leftSites L := by
      intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_range] at hk hj
      omega
    rw [if_neg hn]
    exact cycleNear _ _ _

theorem buildAvg (t n L : ℕ) (hL : 0 < L) (fuel : (L:ℤ) ≤ 2^t * d n) : Good n L := by
  induction t generalizing n L with
  | zero => exact cutoff n L hL (by simpa using fuel)
  | succ t ih =>
    have bound : ((2*L:ℕ):ℤ) ≤ 2^t * d (n+1) := by
      unfold d at *
      push_cast
      rw [pow_succ] at fuel
      rw [pow_succ 4 n]
      linarith
    obtain ⟨μ,hA,hB⟩ := ih (n+1) (2*L) (by omega) bound
    exact combine n L hL (fun _ => μ) (fun _ _ => hB) (fun _ _ => hA)

theorem goodStart (L : ℕ) (hL : 0 < L) : Good 0 L := by
  apply buildAvg L 0 L hL
  simp only [d,pow_zero,mul_one]
  exact_mod_cast (Nat.lt_two_pow_self (n := L)).le


open Filter Topology

def U : Ultrafilter ℕ := Ultrafilter.of atTop

def limitAvg (μ : ℕ → Avg α) (f : α → ℝ) :=
  limUnder (U : Filter ℕ) fun n => (μ n).E f

theorem conv (μ : ℕ → Avg α) {f : α → ℝ} (hf : IsBounded f) :
    Tendsto (fun n => (μ n).E f) (U : Filter ℕ) (𝓝 (limitAvg μ f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C,hC⟩ := hf
  let a := fun n => (μ n).E f
  have h : (Ultrafilter.map a U : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall fun n => abs_le.mp ((μ n).bound hC))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

theorem meanLimit (μ : ℕ → Avg α) : IsMean (limitAvg μ) := by
  refine ⟨?_,?_,?_⟩
  · intro f g hf hg a b
    apply Tendsto.limUnder_eq
    simp only [Avg.lin]
    exact ((conv μ hf).const_mul a).add ((conv μ hg).const_mul b)
  · intro f hf h
    apply ge_of_tendsto (conv μ hf)
    exact Eventually.of_forall fun n =>
      ((μ n).const 0).symm.le.trans ((μ n).mono _ _ h)
  · apply Tendsto.limUnder_eq
    simp only [Avg.const]
    exact tendsto_const_nhds

def Fixed (m : (α → ℝ) → ℝ) (u : α → α) :=
  ∀ f, IsBounded f → m (fun x => f (u x)) = m f

theorem stable (μ : ℕ → Avg α) (u : α → α)
    (h : ∀ n, Near (μ n) u (2 / ((n+1:ℕ):ℝ))) : Fixed (limitAvg μ) u := by
  rintro f ⟨C,hC⟩
  have h₁ := conv μ (f := fun x => f (u x)) ⟨C,fun _ => hC _⟩
  have h₂ := conv μ (f := f) ⟨C,hC⟩
  have h₃ : Tendsto (fun n : ℕ => 2 / ((n+1:ℕ):ℝ) * C) (U : Filter ℕ) (𝓝 (0*C)) :=
    (((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp
      (tendsto_add_atTop_nat 1)).mono_left (Ultrafilter.of_le atTop)).mul_const C
  have hh := le_of_tendsto_of_tendsto (h₁.sub h₂).abs h₃
    (Eventually.of_forall fun n => h n f C hC)
  simpa [sub_eq_zero] using hh


-- Choose representatives of right cosets to project ambient averages to the subgroup.
theorem retract (S : Subgroup D) :
    ∃ p : D → S, ∀ (s : S) (x : D), p (s.val * x) = s * p x := by
  let q : D → Quotient (QuotientGroup.rightRel S) := Quotient.mk _
  have h (x : D) : x * (q x).out⁻¹ ∈ S :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (q x).out_eq)
  refine ⟨fun x => ⟨_, h x⟩, ?_⟩
  intro s x
  have e : q x = q (s.val * x) := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa using s.property
  apply Subtype.ext
  change s.val * x * (q (s.val * x)).out⁻¹ = s.val * (x * (q x).out⁻¹)
  rw [← e,mul_assoc]

theorem transfer (S : Subgroup D) (m : (D → ℝ) → ℝ) (hm : IsMean m)
    (h : ∀ s ∈ S, Fixed m (s * ·)) : IsAmenable S := by
  obtain ⟨p,hp⟩ := retract S
  have bd {f : S → ℝ} (hf : IsBounded f) : IsBounded (f ∘ p) := by
    obtain ⟨C,hC⟩ := hf
    exact ⟨C,fun x => hC (p x)⟩
  refine ⟨fun f => m (f ∘ p),⟨?_,?_,hm.2.2⟩,?_⟩
  · exact fun f g hf hg a b => hm.1 _ _ (bd hf) (bd hg) a b
  · exact fun f hf hpos => hm.2.1 _ (bd hf) (fun x => hpos (p x))
  · intro s f hf
    simpa only [Function.comp_def,hp] using h s.val s.property _ (bd hf)

theorem Fixed.mul {m : (D → ℝ) → ℝ} {g h : D}
    (a : Fixed m (g * ·)) (b : Fixed m (h * ·)) : Fixed m (g * h * ·) := by
  rintro f ⟨C,hC⟩
  simp only [mul_assoc]
  exact (b (fun x => f (g*x)) ⟨C,fun _ => hC _⟩).trans (a f ⟨C,hC⟩)

theorem Fixed.inv {m : (D → ℝ) → ℝ} {g : D}
    (a : Fixed m (g * ·)) : Fixed m (g⁻¹ * ·) := by
  rintro f ⟨C,hC⟩
  simpa only [inv_mul_cancel_left] using (a (fun x => f (g⁻¹*x)) ⟨C,fun _ => hC _⟩).symm


theorem amenable : IsAmenable (G 0) := by
  choose μ hA hB using (fun n : ℕ => goodStart (n+1) (Nat.succ_pos n))
  apply transfer _ (limitAvg μ) (meanLimit μ)
  intro s hs
  change Gen 0 s at hs
  induction hs with
  | a => exact stable μ _ hA
  | b => exact stable μ _ hB
  | unit => intro f _; simp
  | mul _ _ ih jh => exact ih.mul jh
  | inv _ ih => exact ih.inv

end
end Tower


theorem OMA.solution : type_of% @OMA.S_mo_153870.main := by
  exact ⟨Tower.G 0, inferInstance, Tower.amenable, Tower.obstruction 0, Tower.faithful _⟩
