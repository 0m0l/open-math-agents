import OMAStatements.S_mo_415975

/-!
The discriminant form is reduced one orthogonal block at a time.
Co-cyclic reflections lift by factoring the norm on their binary complement.
Generalized Eichler transformations lift by making one vector isotropic
and the other orthogonal to it in the added hyperbolic plane.
-/
-- Credit: @mrcoven94

namespace Mo415975Proof
noncomputable section

abbrev T := AddCircle (1 : ℚ)
def fr (m : ℤ) : T := ↑((m : ℚ)⁻¹)

lemma cz (x : ℚ) : (x : T) = 0 ↔ ∃ z : ℤ, x = z := by
  simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one, eq_comm (a := x)]

lemma kill (m : ℤ) (hm : m ≠ 0) : m • fr m = 0 := by
  unfold fr
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hm)]
  exact (cz _).mpr ⟨1, by simp⟩

lemma num {m : ℤ} (hm : m ≠ 0) {a : T} (ha : m • a = 0) :
    ∃ z : ℤ, a = z • fr m := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
  change m • (x : T) = 0 at ha
  change ∃ z : ℤ, (x : T) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, cz] at ha
  obtain ⟨z, hz⟩ := ha
  refine ⟨z, ?_⟩
  unfold fr
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← hz, mul_comm (m : ℚ), mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hm), mul_one]

lemma vanish {m : ℤ} (hm : m ≠ 0) {z : ℤ} :
    z • fr m = 0 ↔ m ∣ z := by
  unfold fr
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, cz, ← div_eq_mul_inv]
  simp only [div_eq_iff (show (m : ℚ) ≠ 0 by exact_mod_cast hm), dvd_def]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a, by rw [mul_comm] at h; exact_mod_cast h⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a, by push_cast; ring⟩

lemma transfer {A : Type} [AddCommGroup A] {m : ℤ} (hm : m ≠ 0)
    {x : A} (hx : m • x = 0) {a b : ℤ} (e : a • fr m = b • fr m) :
    a • x = b • x := by
  rw [← sub_eq_zero, ← sub_smul, vanish hm] at e
  obtain ⟨k,hk⟩ := e
  rw [← sub_eq_zero, ← sub_smul, hk, mul_comm, mul_smul, hx, smul_zero]

structure Form (A : Type) [AddCommGroup A] where
  q : A → T
  b : A →+ A →+ T
  sym : ∀ x y, b x y = b y x
  add : ∀ x y, q (x + y) = q x + q y + b x y
  scale : ∀ (a : ℤ) x, q (a • x) = (a * a) • q x
  diag : ∀ x, b x x = (2 : ℤ) • q x
  nd : ∀ x, (∀ y, b x y = 0) → x = 0

variable {A : Type} [AddCommGroup A] (F : Form A)

lemma Form.neg (x : A) : F.q (-x) = F.q x := by
  simpa using F.scale (-1) x

lemma Form.sub (x y : A) : F.q (x-y) = F.q x + F.q y - F.b x y := by
  rw [sub_eq_add_neg, F.add, F.neg, map_neg, sub_eq_add_neg]

def Pres (g : A →+ A) := ∀ x, F.q (g x) = F.q x

variable {F} {g : A →+ A}
lemma Pres.pair (hg : Pres F g) (x y : A) : F.b (g x) (g y) = F.b x y := by
  have h := hg (x+y)
  rw [map_add, F.add, F.add, hg x, hg y] at h
  exact add_left_cancel h

lemma Pres.inj (hg : Pres F g) : Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  exact F.nd x fun y => by rw [← hg.pair, hx, map_zero]; rfl

-- A predicate on isometries closed under the two kinds of lift.
structure Steps (F : Form A) (K : AddSubgroup A) (P : (A →+ A) → Prop) : Prop where
  iso : ∀ {g}, P g → Pres F g
  stable : ∀ {g}, P g → ∀ {x}, x ∈ K → g x ∈ K
  reflect : ∀ {g}, P g → ∀ {m : ℤ} {v : A}, m ≠ 0 → v ∈ K → m • v = 0 →
    ∀ t : ℤ, t • F.q v = -fr m →
    ∃ h, P h ∧ ∀ x (a : ℤ), F.b (g x) v = a • fr m → h x = g x + (t*a) • v
  eich : ∀ {g}, P g → ∀ {m : ℤ} {u w : A}, m ≠ 0 → u ∈ K → w ∈ K →
    m • u = 0 → m • w = 0 → F.q u = 0 → F.b u w = 0 →
    ∀ c : ℤ, F.q w = c • fr m →
    ∃ h, P h ∧ ∀ x (a b : ℤ), F.b (g x) u = a • fr m →
      F.b (g x) w = b • fr m → h x = g x + a • w - (b + c*a) • u

variable {K : AddSubgroup A} {P : (A →+ A) → Prop} {m d : ℤ}

-- Here m is a prime power and d is m divided by that prime.
structure Level (F : Form A) (K : AddSubgroup A) (m d : ℤ) : Prop where
  nz : m ≠ 0
  top : d • fr m ≠ 0
  ann : ∀ {x}, x ∈ K → m • x = 0
  inv : ∀ {a : T}, m • a = 0 → d • a ≠ 0 → ∃ t : ℤ, t • a = fr m
  dual : ∀ {x}, x ∈ K → d • x ≠ 0 → ∃ z ∈ K, F.b x z = fr m
  live : ∃ x ∈ K, d • x ≠ 0
  two : (m = 2*d ∧ ∃ k : ℕ, m = 2^(k+1)) ∨ (2 : ℤ) • (d • fr m) ≠ 0

variable {x y z u w : A}
lemma Level.bn (L : Level F K m d) (hy : y ∈ K) (x : A) :
    ∃ a : ℤ, F.b x y = a • fr m :=
  num L.nz (by rw [← map_zsmul, L.ann hy, map_zero])

lemma Level.big (L : Level F K m d) (h : F.b x y = fr m) : d • x ≠ 0 := by
  intro e
  apply L.top
  rw [← h, F.sym, ← map_zsmul, e, map_zero]

lemma Steps.swap (S : Steps F K P) (hg : P g) (hm : m ≠ 0)
    (hv : y - g x ∈ K) (ha : m • (y - g x) = 0) (hq : F.q y = F.q x)
    (hi : ∃ t : ℤ, t • (F.b y y - F.b y (g x)) = fr m) :
    ∃ h, P h ∧ h x = y ∧ ∀ z, F.b (g z) (y - g x) = 0 → h z = g z := by
  let v := y - g x
  have eq : F.q v = F.b y y - F.b y (g x) := by
    rw [show v = y - g x from rfl, F.sub, (S.iso hg) x, ← hq, F.diag, two_zsmul]
  have eb : F.b (g x) v = -F.q v := by
    rw [eq, show v = y - g x from rfl, map_sub, (S.iso hg).pair, F.sym (g x),
      F.diag x, ← hq, ← F.diag, neg_sub]
  obtain ⟨t,ht⟩ := hi
  rw [← eq] at ht
  obtain ⟨h,ph,hh⟩ := S.reflect hg hm hv ha (-t) (by rw [neg_smul, ht])
  refine ⟨h,ph,?_,fun z e => by simpa using hh z 0 (by simpa using e)⟩
  obtain ⟨a,ea⟩ := num hm (show m • F.b (g x) v = 0 by rw [← map_zsmul, ha, map_zero])
  have e : (-t*a) • fr m = (1 : ℤ) • fr m := by
    rw [mul_smul, ← ea, eb, smul_neg, neg_smul, neg_neg, ht, one_smul]
  rw [hh x a ea, transfer hm ha e, one_smul, add_sub_cancel]

lemma Steps.move (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (hx : x ∈ K) (hy : y ∈ K) (hq : F.q y = F.q x)
    (hi : d • F.b y y ≠ d • F.b y (g x)) :
    ∃ h, P h ∧ h x = y ∧ ∀ z, F.b (g z) (y - g x) = 0 → h z = g z := by
  have hv := K.sub_mem hy (S.stable hg hx)
  refine S.swap hg L.nz hv (L.ann hv) hq (L.inv ?_ ?_)
  · rw [← map_sub, ← map_zsmul, L.ann hv, map_zero]
  · rwa [smul_sub, sub_ne_zero]

lemma Steps.flip (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (hx : x ∈ K) (hi : d • F.b x x ≠ 0) :
    ∃ h, P h ∧ ∀ y, g y = -x → h y = x := by
  obtain ⟨t,ht⟩ := L.inv (by rw [← map_zsmul, L.ann hx, map_zero]) hi
  obtain ⟨h,ph,hh⟩ := S.reflect hg L.nz hx (L.ann hx) (-(t*2))
    (by rw [neg_smul, mul_smul, ← F.diag, ht])
  refine ⟨h,ph,?_⟩
  intro y ey
  obtain ⟨a,ea⟩ := L.bn hx (g y)
  have e : (-(t*2)*a) • fr m = (2 : ℤ) • fr m := by
    rw [show -(t*2)*a = -(2*(t*a)) by ring, neg_smul, mul_smul, mul_smul,
      ← ea, ey, map_neg, AddMonoidHom.neg_apply, smul_neg, ht, smul_neg, neg_neg]
  rw [hh y a ea, ey, transfer L.nz (L.ann hx) e, two_zsmul, neg_add_cancel_left]

lemma even_action {G : Type} [AddCommGroup G] {a : G} (ha : (2 : ℤ) • a = 0)
    {n : ℤ} (hn : 2 ∣ n) : n • a = 0 := by
  obtain ⟨k,rfl⟩ := hn
  rw [mul_comm, mul_smul, ha, smul_zero]

lemma odd_action {G : Type} [AddCommGroup G] {a : G} (ha : (2 : ℤ) • a = 0)
    {n : ℤ} (hn : ¬ 2 ∣ n) : n • a = a := by
  have h := even_action ha (show 2 ∣ n-1 by omega)
  rwa [sub_smul, one_smul, sub_eq_zero] at h

lemma half {a b : T} (ha : (2 : ℤ) • a = 0) (hb : (2 : ℤ) • b = 0)
    (na : a ≠ 0) (nb : b ≠ 0) : a = b := by
  have aux : ∀ c : T, (2 : ℤ) • c = 0 → c ≠ 0 → c = fr 2 := by
    intro c hc nc
    obtain ⟨k,rfl⟩ := num (by decide : (2 : ℤ) ≠ 0) hc
    exact odd_action (kill 2 (by decide)) (mt (vanish (by decide : (2 : ℤ) ≠ 0)).mpr nc)
  exact (aux a ha na).trans (aux b hb nb).symm

lemma twice {G : Type} [AddCommGroup G] (e : m = 2*d) {a : G} (h : m • a = 0) :
    (2 : ℤ) • (d • a) = 0 := by rw [← mul_smul, ← e, h]

lemma Level.bp (L : Level F K m d) (e : m = 2*d) (hy : y ∈ K) (x : A) :
    (2 : ℤ) • (d • F.b x y) = 0 :=
  twice e (by rw [← map_zsmul, L.ann hy, map_zero])

lemma Level.par (L : Level F K m d) (e : m = 2*d) {a : ℤ} :
    d • (a • fr m) = 0 ↔ 2 ∣ a := by
  rw [smul_comm]
  have h := twice e (kill m L.nz)
  exact ⟨fun h' => by
    by_contra hn
    rw [odd_action h hn] at h'
    exact L.top h', even_action h⟩

lemma hensel (a b : ℤ) (n : ℕ) :
    ∃ t : ℤ, (2 : ℤ)^n ∣ a + t + 2*b*t^2 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t,u,hu⟩ := ih
    refine ⟨t + 2^n*u, u + 2*b*t*u + b*2^n*u^2, ?_⟩
    rw [pow_succ]
    linear_combination hu

lemma Level.isotropic (L : Level F K m d) (e : m = 2*d) (pow : ∃ k : ℕ, m = 2^(k+1))
    (hx : x ∈ K) (big : d • x ≠ 0) (a r : ℤ) (hr : 2 ∣ r)
    (hq : F.q x = (r*a) • fr m)
    (ht : ∀ z ∈ K, ∃ b : ℤ, r • F.q z = (2*b) • fr m) :
    ∃ y ∈ K, F.q y = 0 ∧ d • y = d • x := by
  obtain ⟨z,hz,hxz⟩ := L.dual hx big
  obtain ⟨b,hb⟩ := ht z hz
  obtain ⟨k,hk⟩ := pow
  obtain ⟨t,l,hl⟩ := hensel a b (k+1)
  rw [← hk] at hl
  refine ⟨x + (r*t) • z, K.add_mem hx (K.zsmul_mem hz _), ?_, ?_⟩
  · rw [F.add, hq, F.scale, map_zsmul, hxz,
      show r*t*(r*t) = (r*t^2)*r by ring, mul_smul (r*t^2), hb,
      ← mul_smul, ← add_smul, ← add_smul,
      show r*a + r*t^2*(2*b) + r*t = r*(a+t+2*b*t^2) by ring, hl,
      mul_smul, mul_comm m, mul_smul, kill m L.nz, smul_zero, smul_zero]
  · rw [smul_add, smul_comm d (r*t), even_action (twice e (L.ann hz))
      (dvd_mul_of_dvd_left hr t), add_zero]

lemma Level.evenQ (L : Level F K m d) (e : m = 2*d) (_hx : x ∈ K)
    (he : d • F.b x x = 0) : ∃ a : ℤ, F.q x = a • fr m := by
  apply num L.nz
  rw [e, mul_comm, mul_smul, ← F.diag, he]

lemma Level.small (L : Level F K m d) (e : m = 2*d)
    {a : ℤ} (odd : ¬ 2 ∣ a) : ∃ t : ℤ, t • ((2*a) • fr m) = fr d := by
  have hd : d ≠ 0 := by have := L.nz; omega
  obtain ⟨t,ht⟩ := L.inv (a := a • fr m)
    (by rw [smul_comm, kill m L.nz, smul_zero]) (mt (L.par e).mp odd)
  refine ⟨t, ?_⟩
  rw [mul_smul, smul_comm t, ht]
  unfold fr
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, e]
  congr 1
  push_cast
  field_simp

lemma Steps.line (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (hx : x ∈ K) (hi : d • F.b x x ≠ 0)
    (small : d • g x = d • x ∨ (2 : ℤ) • (d • fr m) ≠ 0) :
    ∃ h, P h ∧ h x = x := by
  have doneNeg : ∀ h, P h → h x = -x → ∃ j, P j ∧ j x = x := by
    intro h ph eh
    obtain ⟨j,pj,hj⟩ := S.flip L ph hx hi
    exact ⟨j,pj,hj x eh⟩
  by_cases eq : d • F.b x x = d • F.b x (g x)
  · by_cases en : d • F.b (-x) (-x) = d • F.b (-x) (g x)
    · simp only [map_neg, AddMonoidHom.neg_apply, neg_neg, smul_neg] at en
      have dz : (2 : ℤ) • (d • F.b x x) = 0 := by
        rw [two_zsmul, ← eq_neg_iff_add_eq_zero, eq]
        exact eq.symm.trans en
      obtain ⟨t,ht⟩ := L.inv (by rw [← map_zsmul, L.ann hx, map_zero]) hi
      have hz : (2 : ℤ) • (d • fr m) = 0 := by
        rw [← ht, smul_comm d t, smul_comm (2 : ℤ) t, dz, smul_zero]
      obtain ⟨e,_⟩ := L.two.resolve_right (not_not.mpr hz)
      have hs := small.resolve_right (not_not.mpr hz)
      have hd : d ≠ 0 := by have := L.nz; omega
      obtain ⟨a,ha⟩ := L.bn hx x
      obtain ⟨b,hb⟩ := L.bn (S.stable hg hx) x
      have oa : ¬ 2 ∣ a := by rw [ha] at hi; exact mt (L.par e).mpr hi
      have ob : ¬ 2 ∣ b := by rw [eq,hb] at hi; exact mt (L.par e).mpr hi
      by_cases h : 4 ∣ a-b
      · obtain ⟨h',ph',eh',_⟩ := S.swap (y := -x) hg hd
          (K.sub_mem (K.neg_mem hx) (S.stable hg hx))
          (by rw [smul_sub, smul_neg, hs, sub_eq_zero, neg_eq_iff_add_eq_zero,
                ← two_zsmul, twice e (L.ann hx)]) (F.neg x)
          (by
            simp only [map_neg, AddMonoidHom.neg_apply, neg_neg, ha, hb, sub_neg_eq_add,
              ← add_smul]
            rw [show a+b = 2*((a+b)/2) by omega]
            exact L.small e (by omega))
        exact doneNeg h' ph' eh'
      · obtain ⟨h',ph',eh',_⟩ := S.swap (y := x) hg hd
          (K.sub_mem hx (S.stable hg hx)) (by rw [smul_sub,hs,sub_self]) rfl
          (by rw [ha,hb, ← sub_smul, show a-b = 2*((a-b)/2) by omega]
              exact L.small e (by omega))
        exact ⟨h',ph',eh'⟩
    obtain ⟨h,ph,eh,_⟩ := S.move L hg hx (K.neg_mem hx) (F.neg x) en
    exact doneNeg h ph eh
  obtain ⟨h,ph,eh,_⟩ := S.move L hg hx hx rfl eq
  exact ⟨h,ph,eh⟩

lemma Pres.big (hg : Pres F g) (hx : d • x ≠ 0) : d • g x ≠ 0 := by
  rw [← map_zsmul]
  exact fun h => hx (hg.inj (h.trans (map_zero g).symm))

lemma Level.detect (L : Level F K m d) (hx : x ∈ K) (hy : y ∈ K)
    (h : ∀ z ∈ K, d • F.b x z = d • F.b y z) : d • x = d • y := by
  rw [← sub_eq_zero, ← smul_sub]
  by_contra ne
  obtain ⟨z,hz,he⟩ := L.dual (K.sub_mem hx hy) ne
  apply L.top
  rw [← he,map_sub,AddMonoidHom.sub_apply,smul_sub,h z hz,sub_self]

lemma Level.sumdiag (L : Level F K m d) (e : m = 2*d) (hy : y ∈ K) (x : A) :
    d • F.b (x+y) (x+y) = d • F.b x x + d • F.b y y := by
  simp only [map_add, AddMonoidHom.add_apply, F.sym y x, smul_add]
  have h := L.bp e hy x
  rw [two_zsmul] at h
  calc
    _ = d • F.b x x + d • F.b y y + (d • F.b x y + d • F.b x y) := by abel
    _ = _ := by rw [h,add_zero]

lemma Level.same (L : Level F K m d) (e : m = 2*d) (hy : y ∈ K)
    (h : d • F.b x y ≠ 0) : d • F.b x y = d • fr m :=
  half (L.bp e hy x) (twice e (kill m L.nz)) h L.top

-- Two nonzero linear functionals over the field of two elements
-- have a common nonzero value on the even subspace.
lemma Steps.evenVec [Finite A] (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (e : m = 2*d) (hx : x ∈ K) (hi : d • F.b x x ≠ 0) (ne : d • g x ≠ d • x) :
    ∃ v ∈ K, d • F.b v v = 0 ∧ d • F.b x v = d • fr m ∧ d • F.b (g x) v = d • fr m := by
  have sur : ∀ z ∈ K, ∃ a ∈ K, g a = z := by
    let f : K → K := fun a => ⟨g a, S.stable hg a.2⟩
    intro z hz
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective (f := f)
      (fun _ _ h => Subtype.ext ((S.iso hg).inj (congrArg Subtype.val h))) ⟨z,hz⟩
    exact ⟨a,a.2,congrArg Subtype.val ha⟩
  have ex : ∃ z ∈ K, d • F.b x z ≠ d • F.b z z := by
    by_contra! h
    apply ne
    apply L.detect (S.stable hg hx) hx
    intro z hz
    rw [h z hz]
    obtain ⟨a,ha,rfl⟩ := sur z hz
    rw [(S.iso hg).pair,(S.iso hg).pair,h a ha]
  obtain ⟨z,hz,ez⟩ := ex
  have aux : ∃ v ∈ K, d • F.b v v = 0 ∧ d • F.b x v = d • fr m := by
    by_cases dz : d • F.b z z = 0
    · rw [dz] at ez
      exact ⟨z,hz,dz,L.same e hz ez⟩
    have h0 : d • F.b x z = 0 := by
      by_contra hn
      exact ez ((L.same e hz hn).trans (L.same e hz dz).symm)
    refine ⟨x+z,K.add_mem hx hz,?_,?_⟩
    · rw [L.sumdiag e hz,L.same e hz dz,← L.same e hx hi,← two_zsmul,L.bp e hx]
    · rw [map_add,smul_add,h0,add_zero,L.same e hx hi]
  obtain ⟨v,hv,dv,xv⟩ := aux
  have hv' := S.stable hg hv
  have dv' : d • F.b (g v) (g v) = 0 := by rw [(S.iso hg).pair,dv]
  have yv' : d • F.b (g x) (g v) = d • fr m := by rw [(S.iso hg).pair,xv]
  by_cases a : d • F.b (g x) v = 0
  · by_cases b : d • F.b x (g v) = 0
    · exact ⟨v+g v,K.add_mem hv hv',by rw [L.sumdiag e hv',dv,dv',add_zero],
        by rw [map_add,smul_add,xv,b,add_zero],by rw [map_add,smul_add,a,yv',zero_add]⟩
    exact ⟨g v,hv',dv',L.same e hv' b,yv'⟩
  exact ⟨v,hv,dv,xv,L.same e hv a⟩

lemma Level.correct (L : Level F K m d) (e : m = 2*d) (hu : u ∈ K)
    (big : d • u ≠ 0) (hw : w ∈ K) (ort : d • F.b u w = 0) :
    ∃ v ∈ K, F.b u v = 0 ∧ d • v = d • w := by
  obtain ⟨z,hz,ez⟩ := L.dual hu big
  obtain ⟨a,ha⟩ := L.bn hw u
  rw [ha,L.par e] at ort
  exact ⟨w-a • z,K.sub_mem hw (K.zsmul_mem hz _),
    by rw [map_sub,map_zsmul,ha,ez,sub_self],
    by rw [smul_sub,smul_comm d a,even_action (twice e (L.ann hz)) ort,sub_zero]⟩

lemma Level.change (h : d • x = d • y) (F : Form A) (z : A) :
    d • F.b z x = d • F.b z y := by rw [← map_zsmul,h,map_zsmul]

lemma Level.diagChange (h : d • x = d • y) (F : Form A) :
    d • F.b x x = d • F.b y y := by
  rw [Level.change h F x,F.sym x y,Level.change h F y]

lemma Steps.adjust (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (e : m = 2*d) (hu : u ∈ K) (big : d • u ≠ 0) (qu : F.q u = 0)
    (hw : w ∈ K) (ort : d • F.b u w = 0) (dw : d • F.b w w = 0)
    (yu : d • F.b (g x) u = 0) (yw : d • F.b (g x) w ≠ 0) :
    ∃ h, P h ∧ d • h x = d • g x - d • u := by
  obtain ⟨v,hv,uv,dv⟩ := L.correct e hu big hw ort
  obtain ⟨c,hc⟩ := L.evenQ e hv ((Level.diagChange dv F).trans dw)
  obtain ⟨h,ph,hh⟩ := S.eich hg L.nz hu hv (L.ann hu) (L.ann hv) qu uv c hc
  obtain ⟨a,ha⟩ := L.bn hu (g x)
  obtain ⟨b,hb⟩ := L.bn hv (g x)
  rw [ha,L.par e] at yu
  rw [← Level.change dv F,hb] at yw
  have od := mt (L.par e).mpr yw
  have ca := dvd_mul_of_dvd_left yu c
  rw [mul_comm] at ca
  exact ⟨h,ph,by rw [hh x a b ha hb,smul_sub,smul_add,smul_comm d a,
    even_action (twice e (L.ann hv)) yu,add_zero,smul_comm d (b+c*a),
    odd_action (twice e (L.ann hu)) (show ¬ 2 ∣ b+c*a by omega)]⟩

lemma Steps.oddLine [Finite A] (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (hx : x ∈ K) (hi : d • F.b x x ≠ 0) :
    ∃ h, P h ∧ h x = x := by
  by_cases small : d • g x = d • x ∨ (2 : ℤ) • (d • fr m) ≠ 0
  · exact S.line L hg hx hi small
  push Not at small
  obtain ⟨e,pow⟩ := L.two.resolve_right (not_not.mpr small.2)
  have hy := S.stable hg hx
  by_cases eq : d • F.b x x = d • F.b x (g x)
  case neg =>
    obtain ⟨h,ph,eh,_⟩ := S.move L hg hx hx rfl eq
    exact ⟨h,ph,eh⟩
  obtain ⟨a,ha⟩ := L.bn hx x
  obtain ⟨b,hb⟩ := L.bn hy x
  have oa : ¬ 2 ∣ a := by rw [ha] at hi; exact mt (L.par e).mpr hi
  have ob : ¬ 2 ∣ b := by rw [eq,hb] at hi; exact mt (L.par e).mpr hi
  have ex : ∃ z ∈ K, d • z = d • g x - d • x ∧ ∃ c : ℤ, F.q z = (4*c) • fr m := by
    by_cases h : 4 ∣ a-b
    · obtain ⟨c,hc⟩ := h
      exact ⟨g x - x,K.sub_mem hy hx,smul_sub ..,c,by
        rw [F.sub,(S.iso hg) x,← two_zsmul,← F.diag,F.sym (g x),ha,hb,← sub_smul,hc]⟩
    obtain ⟨c,hc⟩ : 4 ∣ a+b := by omega
    exact ⟨g x + x,K.add_mem hy hx,by
      have hn : d • x = -(d • x) := by rw [eq_neg_iff_add_eq_zero,← two_zsmul,twice e (L.ann hx)]
      rw [smul_add,sub_eq_add_neg,← hn],c,by
      rw [F.add,(S.iso hg) x,← two_zsmul,← F.diag,F.sym (g x),ha,hb,← add_smul,hc]⟩
  obtain ⟨z,hz,dz,c,hc⟩ := ex
  obtain ⟨u,hu,qu,du⟩ := L.isotropic e pow hz
    (by rw [dz,sub_ne_zero]; exact small.1) c 4 (by decide) hc (by
      intro t ht
      obtain ⟨l,hl⟩ := L.bn ht t
      exact ⟨l,by rw [show (4 : ℤ) = 2*2 by decide,mul_smul,← F.diag,hl,mul_smul]⟩)
  rw [dz] at du
  obtain ⟨w,hw,dw,xw,yw⟩ := S.evenVec L hg e hx hi small.1
  obtain ⟨h,ph,dh⟩ := S.adjust (x := x) L hg e hu (by rw [du,sub_ne_zero]; exact small.1)
    qu hw (by
      rw [F.sym,← map_zsmul,du,map_sub,map_zsmul,map_zsmul,F.sym w,F.sym w,yw,xw,sub_self])
    dw (by
      rw [← map_zsmul (F.b (g x)),du,map_sub,map_zsmul (F.b (g x)),map_zsmul (F.b (g x)),(S.iso hg).pair,F.sym (g x),eq,sub_self])
    (by rw [yw];exact L.top)
  exact S.line L ph hx hi (.inl (by rw [dh,du,sub_sub_cancel]))

def Quiet (F : Form A) (K : AddSubgroup A) (d : ℤ) := ∀ x ∈ K, d • F.b x x = 0

lemma Steps.hyper [Finite A] (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (e : m = 2*d) (quiet : Quiet F K d)
    (hx : x ∈ K) (big : d • x ≠ 0) (qx : F.q x = 0) :
    ∃ h, P h ∧ h x = x ∧ ∃ z ∈ K, F.b x z = fr m ∧ h z = z := by
  have hy := S.stable hg hx
  obtain ⟨w,hw,xw⟩ := L.dual hx big
  have aux : ∃ h, P h ∧ h x = x := by
    by_cases xy : d • F.b x (g x) = 0
    case neg =>
      obtain ⟨h,ph,eh,_⟩ := S.move L hg hx hx rfl (by rw [quiet x hx]; exact Ne.symm xy)
      exact ⟨h,ph,eh⟩
    obtain ⟨u,hu,yu⟩ := L.dual hy ((S.iso hg).big big)
    have both : ∃ v ∈ K, d • F.b x v ≠ 0 ∧ d • F.b (g x) v ≠ 0 := by
      by_cases a : d • F.b x u = 0
      · by_cases b : d • F.b (g x) w = 0
        · exact ⟨w+u,K.add_mem hw hu,
            by rw [map_add,smul_add,a,add_zero,xw]; exact L.top,
            by rw [map_add,smul_add,b,zero_add,yu]; exact L.top⟩
        exact ⟨w,hw,by rw [xw];exact L.top,b⟩
      exact ⟨u,hu,a,by rw [yu];exact L.top⟩
    obtain ⟨v,hv,xv,yv⟩ := both
    obtain ⟨a,ha⟩ := L.evenQ e hv (quiet v hv)
    obtain ⟨t,ht⟩ := L.inv (by rw [← map_zsmul,L.ann hv,map_zero]) xv
    let z := v - (a*t) • x
    have hz : z ∈ K := K.sub_mem hv (K.zsmul_mem hx _)
    have qz : F.q z = F.q x := by
      unfold z
      rw [F.sub,ha,F.scale,qx,smul_zero,add_zero,map_zsmul,F.sym v,mul_smul,ht,sub_self]
    have yz : d • F.b z (g x) ≠ 0 := by
      unfold z
      rw [F.sym,map_sub,map_zsmul,smul_sub,smul_comm d (a*t),F.sym (g x) x,
        xy,smul_zero,sub_zero]
      exact yv
    obtain ⟨h,ph,eh,_⟩ := S.move L hg hx hz qz (by rw [quiet z hz]; exact Ne.symm yz)
    obtain ⟨j,pj,ej,_⟩ := S.move L ph hx hx rfl (by
      rw [quiet x hx,eh,show z = v - (a*t) • x from rfl,map_sub,map_zsmul,smul_sub,
        smul_comm d (a*t),quiet x hx,smul_zero,sub_zero]
      exact Ne.symm xv)
    exact ⟨j,pj,ej⟩
  obtain ⟨h,ph,ex⟩ := aux
  have xh : F.b x (h w) = fr m := by
    simpa only [ex,xw] using (S.iso ph).pair x w
  have hv := K.sub_mem hw (S.stable ph hw)
  have xv : F.b x (w-h w) = 0 := by rw [map_sub,xw,xh,sub_self]
  obtain ⟨c,hc⟩ := L.evenQ e hv (quiet _ hv)
  obtain ⟨j,pj,hj⟩ := S.eich ph L.nz hx hv (L.ann hx) (L.ann hv) qx xv c hc
  refine ⟨j,pj,?_,w,hw,xw,?_⟩
  · rw [hj x 0 0 (by rw [ex,F.diag,qx,smul_zero,zero_smul]) (by rw [ex,xv,zero_smul])]
    simp [ex]
  obtain ⟨b,hb⟩ := L.bn hv (h w)
  have eq : (b+c*1) • fr m = (0 : ℤ) • fr m := by
    have E := F.add (h w) (w-h w)
    rw [add_sub_cancel,(S.iso ph) w,hc,hb] at E
    rw [mul_one,add_smul,zero_smul,add_comm]
    exact add_left_cancel (a := F.q w) (by rw [← add_assoc,← E,add_zero])
  rw [hj w 1 b (by rw [F.sym,xh,one_smul]) hb,transfer L.nz (L.ann hx) eq,
    zero_smul,sub_zero,one_smul,add_sub_cancel]

lemma Steps.kick (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (e : m = 2*d) (hv : w ∈ K) (qv : m • F.q w = 0) (iv : d • F.q w ≠ 0)
    (xv : d • F.b x w ≠ 0) (yv : d • F.b (g x) w ≠ 0) (xy : d • F.b x (g x) = 0) :
    ∃ h, P h ∧ d • F.b x (h x) ≠ 0 ∧ ∀ z, F.b (g z) w = 0 → h z = g z := by
  obtain ⟨t,ht⟩ := L.inv qv iv
  obtain ⟨h,ph,hh⟩ := S.reflect hg L.nz hv (L.ann hv) (-t) (by rw [neg_smul,ht])
  obtain ⟨a,ha⟩ := L.bn hv (g x)
  have todd : ¬ 2 ∣ t := by
    intro he
    apply L.top
    rw [← ht,smul_comm,even_action (twice e qv) he]
  rw [ha] at yv
  have ao := mt (L.par e).mpr yv
  have o : ¬ 2 ∣ -t*a := by
    exact fun h' => (Int.prime_two.dvd_mul.mp h').elim (fun h'' => todd (by omega)) ao
  refine ⟨h,ph,?_,fun z hz => by simpa using hh z 0 (by simpa using hz)⟩
  rw [hh x a ha,map_add,map_zsmul,smul_add,xy,zero_add,smul_comm d (-t*a),
    odd_action (L.bp e hv x) o]
  exact xv

lemma Steps.plane (S : Steps F K P) (L : Level F K m d) (hg : P g)
    (e : m = 2*d) (pow : ∃ k : ℕ, m = 2^(k+1)) (quiet : Quiet F K d)
    (no : ¬∃ u ∈ K, d • u ≠ 0 ∧ F.q u = 0)
    (hx : x ∈ K) (hz : z ∈ K) (xz : F.b x z = fr m) :
    ∃ h, P h ∧ h x = x ∧ h z = z := by
  have qm : ∀ v ∈ K, m • F.q v = 0 := by
    intro v hv
    rw [e,mul_comm,mul_smul,← F.diag,quiet v hv]
  have prim : ∀ v ∈ K, d • v ≠ 0 → d • F.q v ≠ 0 := by
    intro v hv dv eq
    obtain ⟨a,ha⟩ := num L.nz (qm v hv)
    rw [ha,L.par e] at eq
    obtain ⟨b,rfl⟩ := eq
    obtain ⟨u,hu,qu,du⟩ := L.isotropic e pow hv dv b 2 (dvd_refl _) ha (by
      intro t ht
      obtain ⟨r,hr⟩ := num L.nz (qm t ht)
      exact ⟨r,by rw [hr,mul_smul]⟩)
    exact no ⟨u,hu,by rw [du];exact dv,qu⟩
  have dx := L.big xz
  have dz := L.big ((F.sym z x).trans xz)
  have start : ∃ h, P h ∧ d • F.b x (h x) ≠ 0 := by
    by_cases xy : d • F.b x (g x) = 0
    case neg => exact ⟨g,hg,xy⟩
    have same : d • g x = d • x := by
      by_contra ne
      apply prim _ (K.sub_mem (S.stable hg hx) hx) (by rw [smul_sub,sub_ne_zero];exact ne)
      rw [F.sub,(S.iso hg) x,← two_zsmul,← F.diag,F.sym (g x),smul_sub,quiet x hx,xy,sub_self]
    obtain ⟨h,ph,hx',_⟩ := S.kick L hg e hz (qm z hz) (prim z hz dz)
      (by rw [xz];exact L.top)
      (by rw [F.sym,Level.change same F,F.sym,xz];exact L.top) xy
    exact ⟨h,ph,hx'⟩
  obtain ⟨h,ph,eh⟩ := start
  obtain ⟨j,pj,ej,_⟩ := S.move L ph hx hx rfl (by rw [quiet x hx];exact Ne.symm eh)
  have nextStep : ∃ f, P f ∧ f x = x ∧ d • F.b z (f z) ≠ 0 := by
    by_cases zz : d • F.b z (j z) = 0
    case neg => exact ⟨j,pj,ej,zz⟩
    obtain ⟨a,ha⟩ := L.bn hx x
    have ae := quiet x hx
    rw [ha,L.par e] at ae
    let v := x - a • z
    have hv : v ∈ K := K.sub_mem hx (K.zsmul_mem hz _)
    have dv : d • v = d • x := by
      unfold v
      rw [smul_sub,smul_comm d a,even_action (twice e (L.ann hz)) ae,sub_zero]
    have xv : F.b x v = 0 := by unfold v; rw [map_sub,map_zsmul,ha,xz,sub_self]
    obtain ⟨f,pf,ef,fixx⟩ := S.kick (x := z) L pj e hv (qm v hv)
      (prim v hv (by rw [dv];exact dx))
      (by rw [Level.change dv F,F.sym,xz];exact L.top)
      (by rw [Level.change dv F,← ej, (S.iso pj).pair,F.sym,xz];exact L.top) zz
    exact ⟨f,pf,(fixx x (by rw [ej,xv])).trans ej,ef⟩
  obtain ⟨f,pf,fx,ef⟩ := nextStep
  obtain ⟨k,pk,ek,fk⟩ := S.move L pf hz hz rfl (by rw [quiet z hz];exact Ne.symm ef)
  exact ⟨k,pk,(fk x (by rw [map_sub,(S.iso pf).pair,fx,sub_self])).trans fx,ek⟩

def Regular (F : Form A) (H : AddSubgroup A) :=
  ∀ x ∈ H, (∀ y ∈ H, F.b x y = 0) → x = 0

-- The image of the difference from the identity lies in H.
def Supported (H : AddSubgroup A) (g : A →+ A) := ∀ x, g x - x ∈ H

variable {H : AddSubgroup A}
lemma primary [Finite A] (reg : Regular F H) (ne : H ≠ ⊥) :
    ∃ (K : AddSubgroup A) (m d : ℤ), K ≤ H ∧ Level F K m d ∧
      ∀ g, Supported H g → ∀ x ∈ K, g x ∈ K := by
  let N := AddMonoid.exponent H
  have hn : N ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  have killN (x : A) (hx : x ∈ H) : (N : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact congrArg Subtype.val (AddMonoid.exponent_nsmul_eq_zero (⟨x,hx⟩ : H))
  have ng : N ≠ 1 := by
    intro he
    apply ne
    apply bot_unique
    intro x hx
    simpa [he] using killN x hx
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd ng
  obtain ⟨k,r,hr,hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  cases k with
  | zero => simp only [pow_zero,one_mul] at hnr; exact (hr (hnr ▸ dp)).elim
  | succ k =>
    let m : ℤ := (p : ℤ)^(k+1)
    let d : ℤ := (p : ℤ)^k
    have dm : m = p*d := by unfold m d; rw [pow_succ']
    have mn : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have dn : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have nt : (N : ℤ) = m*r := by unfold m;exact_mod_cast hnr
    have top : d • fr m ≠ 0 := by
      intro h
      obtain ⟨l,hl⟩ := (vanish mn).mp h
      rw [dm,mul_comm (p : ℤ),mul_assoc] at hl
      have h1 := mul_left_cancel₀ dn ((mul_one d).trans hl)
      have h2 : p ∣ 1 := by exact_mod_cast (show (p : ℤ) ∣ 1 from ⟨l,h1⟩)
      exact hp.not_dvd_one h2
    have cop : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → IsCoprime m a := by
      intro a ha
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
      rwa [Int.natCast_dvd] at ha
    have inv : ∀ {a : T}, m • a = 0 → d • a ≠ 0 → ∃ t : ℤ, t • a = fr m := by
      intro a ha na
      obtain ⟨z,rfl⟩ := num mn ha
      have np : ¬ (p : ℤ) ∣ z := by
        rintro ⟨l,rfl⟩
        apply na
        rw [← mul_smul,← mul_assoc,mul_comm d,← dm,mul_comm,mul_smul,kill m mn,smul_zero]
      obtain ⟨s,t,st⟩ := cop z np
      exact ⟨t,by
        calc
          _ = (s*m+t*z) • fr m := by rw [add_smul,mul_smul,mul_smul,kill m mn,smul_zero,zero_add]
          _ = _ := by rw [st,one_smul]⟩
    let J := H ⊓ (m • (AddMonoidHom.id A : A →+ A)).ker
    have mem : ∀ {x : A}, x ∈ J ↔ x ∈ H ∧ m • x = 0 := fun {_} => Iff.rfl
    have ann : ∀ {x}, x ∈ J → m • x = 0 := fun {_} hx => (mem.mp hx).2
    have lift : ∀ y ∈ H, (r : ℤ) • y ∈ J := by
      intro y hy
      exact mem.mpr ⟨H.zsmul_mem hy _,by rw [← mul_smul,← nt,killN y hy]⟩
    refine ⟨J,m,d,inf_le_left,⟨mn,top,ann,inv,?_,?_,?_⟩,?_⟩
    · intro x hx big
      have ex : ∃ z ∈ J, d • F.b x z ≠ 0 := by
        by_contra! h
        have hrx : (r : ℤ) • (d • x) = 0 := by
          apply reg _ (H.zsmul_mem (H.zsmul_mem hx.1 _) _)
          intro y hy
          rw [F.sym,map_zsmul,map_zsmul,F.sym y,smul_comm,← map_zsmul (F.b x) (r : ℤ)]
          exact h _ (lift y hy)
        obtain ⟨a,b,hab⟩ := cop r (by exact_mod_cast hr)
        apply big
        calc
          _ = (a*m + b*r) • (d • x) := by rw [hab,one_smul]
          _ = 0 := by rw [add_smul,mul_smul,mul_smul,hrx,smul_comm m d,ann hx]; simp
      obtain ⟨z,hz,bz⟩ := ex
      obtain ⟨t,ht⟩ := inv (by rw [← map_zsmul,ann hz,map_zero]) bz
      exact ⟨t • z,J.zsmul_mem hz _,by rw [map_zsmul,ht]⟩
    · by_contra! h
      have dd : N ∣ p^k*r := by
        apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
        intro y
        apply Subtype.ext
        change (p^k*r) • (y : A) = 0
        rw [← natCast_zsmul]
        push_cast
        rw [mul_smul]
        exact h _ (lift y y.2)
      have pos : 0 < r := by
        by_contra! hr0
        simp [Nat.eq_zero_of_le_zero hr0] at hnr
        exact hn hnr
      have pp := hp.pos
      have lt := Nat.le_of_dvd (by positivity) dd
      rw [hnr,pow_succ] at lt
      exact (not_lt_of_ge lt) (Nat.mul_lt_mul_of_pos_right
        (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < p^k by positivity)) pos)
    · by_cases two : p = 2
      · left; exact ⟨by simpa [two] using dm,k,by simp [m,two]⟩
      right
      intro eq
      obtain ⟨l,hl⟩ := (vanish mn).mp (show (2*d) • fr m = 0 by rw [mul_smul,eq])
      rw [dm,mul_assoc, mul_comm d l,← mul_assoc] at hl
      have h2 : p ∣ 2 := by
        exact_mod_cast (show (p : ℤ) ∣ 2 from ⟨l,mul_right_cancel₀ dn hl⟩)
      exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · intro g hg x hx
      exact mem.mpr ⟨by simpa using H.add_mem (hg x) (mem.mp hx).1,
        by rw [← map_zsmul,ann hx,map_zero]⟩

lemma Steps.restrict (S : Steps F ⊤ P) (sub : K ≤ H)
    (st : ∀ g, Supported H g → ∀ x ∈ K, g x ∈ K) :
    Steps F K (fun g => P g ∧ Supported H g) where
  iso hg := S.iso hg.1
  stable hg := by intro x hx; exact st _ hg.2 x hx
  reflect := by
    intro g hg m v hm hv av t et
    obtain ⟨h,ph,hh⟩ := S.reflect hg.1 hm (show v ∈ (⊤ : AddSubgroup A) from trivial) av t et
    refine ⟨h,⟨ph,?_⟩,hh⟩
    intro x
    obtain ⟨a,ha⟩ := num hm (show m • F.b (g x) v = 0 by rw [← map_zsmul,av,map_zero])
    rw [hh x a ha,add_sub_right_comm]
    exact H.add_mem (hg.2 x) (H.zsmul_mem (sub hv) _)
  eich := by
    intro g hg m u w hm hu hw au aw qu uw c hc
    obtain ⟨h,ph,hh⟩ := S.eich hg.1 hm (show u ∈ (⊤ : AddSubgroup A) from trivial)
      (show w ∈ (⊤ : AddSubgroup A) from trivial) au aw qu uw c hc
    refine ⟨h,⟨ph,?_⟩,hh⟩
    intro x
    obtain ⟨a,ha⟩ := num hm (show m • F.b (g x) u = 0 by rw [← map_zsmul,au,map_zero])
    obtain ⟨b,hb⟩ := num hm (show m • F.b (g x) w = 0 by rw [← map_zsmul,aw,map_zero])
    rw [hh x a b ha hb,sub_right_comm,add_sub_right_comm]
    exact H.sub_mem (H.add_mem (hg.2 x) (H.zsmul_mem (sub hw) _)) (H.zsmul_mem (sub hu) _)

lemma Pres.perp (hg : Pres F g) (hx : g x = x) (y : A) : F.b x (g y - y) = 0 := by
  have h := hg.pair x y
  rw [hx] at h
  rw [map_sub,h,sub_self]

-- Orthogonally remove a fixed line or a fixed binary block.
lemma Level.cut (L : Level F K m d) (sub : K ≤ H) (reg : Regular F H)
    (hg : Pres F g) (hs : Supported H g) (hx : x ∈ K) (hz : z ∈ K)
    (fx : g x = x) (fz : g z = z) (xz : d • F.b x z ≠ 0)
    (aux : x = z ∨ d • F.b x x = 0) :
    ∃ J < H, Regular F J ∧ Supported J g := by
  let J := H ⊓ ((F.b x).ker ⊓ (F.b z).ker)
  have jm (v : A) : v ∈ J ↔ v ∈ H ∧ F.b x v = 0 ∧ F.b z v = 0 := Iff.rfl
  refine ⟨J,lt_of_le_not_ge inf_le_left (fun h => xz ?_),?_,
    fun y => (jm _).mpr ⟨hs y,hg.perp fx y,hg.perp fz y⟩⟩
  · rw [((jm z).mp (h (sub hz))).2.1,smul_zero]
  intro v hv orth
  obtain ⟨vh,xv,zv⟩ := (jm v).mp hv
  rw [F.sym] at xv zv
  apply reg v vh
  intro y hy
  have coeff : ∀ (a b t : A), a ∈ K → b ∈ K → d • F.b a b ≠ 0 →
      ∃ n : ℤ, F.b a (t - n • b) = 0 := by
    intro a b t ha hb h
    obtain ⟨s,es⟩ := L.inv (by rw [← map_zsmul,L.ann hb,map_zero]) h
    obtain ⟨c,ec⟩ := L.bn ha t
    exact ⟨c*s,by rw [map_sub,map_zsmul,mul_smul,es,F.sym a t,ec,sub_self]⟩
  obtain ⟨n,hn⟩ := coeff x z y hx hz xz
  let u := y - n • z
  have uh : u ∈ H := H.sub_mem hy (H.zsmul_mem (sub hz) _)
  have vu : F.b v u = F.b v y := by unfold u;rw [map_sub,map_zsmul,zv,smul_zero,sub_zero]
  rw [← vu]
  rcases aux with rfl | xx
  · exact orth u ((jm u).mpr ⟨uh,hn,hn⟩)
  obtain ⟨a,ha⟩ := coeff x z x hx hz xz
  let w := x - a • z
  have hw : w ∈ K := K.sub_mem hx (K.zsmul_mem hz _)
  have zw : d • F.b z w ≠ 0 := by
    have zz : d • (a • F.b x z) = 0 := by
      rw [map_sub,map_zsmul,sub_eq_zero] at ha
      rwa [← ha]
    obtain ⟨s,es⟩ := L.inv (by rw [← map_zsmul,L.ann hz,map_zero]) xz
    have aw : d • (a • z) = 0 := by
      rw [← mul_smul]
      refine (transfer L.nz (L.ann hz) (b := 0) ?_).trans (zero_smul ℤ z)
      rw [zero_smul,← es,smul_comm,mul_smul,zz,smul_zero]
    unfold w
    rw [map_sub,smul_sub,← map_zsmul (F.b z) d (a • z),aw,map_zero,sub_zero,F.sym]
    exact xz
  obtain ⟨l,hl⟩ := coeff z w u hz hw zw
  have vw : F.b v w = 0 := by unfold w;rw [map_sub,map_zsmul,xv,zv,smul_zero,sub_zero]
  have h := orth (u-l • w) ((jm _).mpr ⟨H.sub_mem uh (H.zsmul_mem (sub hw) _),
    by rw [map_sub,map_zsmul,show F.b x w = 0 from ha,show F.b x u = 0 from hn,smul_zero,sub_zero],hl⟩)
  rwa [map_sub,map_zsmul,vw,smul_zero,sub_zero] at h

lemma generation [Finite A] (S : Steps F ⊤ P) (hg : P g) : P (AddMonoidHom.id A) := by
  suffices ∀ H : AddSubgroup A, Regular F H → ∀ g, P g → Supported H g →
      P (AddMonoidHom.id A) from
    this ⊤ (fun x _ h => F.nd x fun y => h y trivial) g hg (fun _ => trivial)
  intro H
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    intro reg f pf sf
    by_cases ne : H = ⊥
    · have eq : f = AddMonoidHom.id A := by
        ext x
        have h := sf x
        rw [ne,AddSubgroup.mem_bot,sub_eq_zero] at h
        exact h
      exact eq ▸ pf
    obtain ⟨K,m,d,sub,L,st⟩ := primary reg ne
    have R := S.restrict sub st
    have pg : P f ∧ Supported H f := ⟨pf,sf⟩
    by_cases quiet : Quiet F K d
    · obtain ⟨x,hx,big⟩ := L.live
      obtain ⟨z,hz,xz⟩ := L.dual hx big
      have two : m = 2*d ∧ ∃ k : ℕ, m = 2^(k+1) := by
        apply L.two.resolve_right
        intro n
        apply n
        have h := quiet (x+z) (K.add_mem hx hz)
        simp only [map_add,AddMonoidHom.add_apply,F.sym z x,smul_add,quiet x hx,
          quiet z hz,zero_add,add_zero,xz] at h
        rwa [two_zsmul]
      have ex : ∃ j, (P j ∧ Supported H j) ∧
          ∃ u ∈ K, ∃ w ∈ K, j u = u ∧ j w = w ∧ F.b u w = fr m := by
        by_cases iso : ∃ u ∈ K, d • u ≠ 0 ∧ F.q u = 0
        · obtain ⟨u,hu,du,qu⟩ := iso
          obtain ⟨j,pj,ju,w,hw,uw,jw⟩ := R.hyper L pg two.1 quiet hu du qu
          exact ⟨j,pj,u,hu,w,hw,ju,jw,uw⟩
        obtain ⟨j,pj,jx,jz⟩ := R.plane L pg two.1 two.2 quiet iso hx hz xz
        exact ⟨j,pj,x,hx,z,hz,jx,jz,xz⟩
      obtain ⟨j,pj,u,hu,w,hw,ju,jw,uw⟩ := ex
      obtain ⟨J,lt,r,s⟩ := L.cut sub reg (R.iso pj) pj.2 hu hw ju jw
        (by rw [uw];exact L.top) (.inr (quiet _ hu))
      exact ih J lt r j pj.1 s
    unfold Quiet at quiet
    push Not at quiet
    obtain ⟨x,hx,hi⟩ := quiet
    obtain ⟨j,pj,jx⟩ := R.oddLine L pg hx hi
    obtain ⟨J,lt,r,s⟩ := L.cut sub reg (R.iso pj) pj.2 hx hx jx jx hi (.inl rfl)
    exact ih J lt r j pj.1 s

open OMA.S_mo_415975 Matrix

section Lattice

variable {I : Type}
abbrev V (I : Type) := I → ℚ
abbrev Mat (I : Type) := Matrix I I ℤ
def rat (C : Mat I) := C.map (Int.castRingHom ℚ)
def pair [Fintype I] (C : Mat I) (x y : V I) : ℚ := x ⬝ᵥ (rat C *ᵥ y)
def Q [Fintype I] (C : Mat I) (x : V I) : ℚ := pair C x x / 2
def red (x : V I) : I → T := fun i => ↑(x i)
def Whole (x : ℚ) := (x : T) = 0
variable {C : Mat I} {a b : ℚ} {v w : V I}

lemma wi (z : ℤ) : Whole z := (cz _).mpr ⟨z,rfl⟩
lemma Whole.int (h : Whole a) : ∃ z : ℤ, a = z := (cz _).mp h
lemma Whole.add (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  unfold Whole at *
  rw [AddCircle.coe_add,ha,hb,add_zero]
lemma Whole.sub (ha : Whole a) (hb : Whole b) : Whole (a-b) := by
  unfold Whole at *
  rw [AddCircle.coe_sub,ha,hb,sub_zero]
lemma Whole.mul (ha : Whole a) (hb : Whole b) : Whole (a*b) := by
  obtain ⟨s,rfl⟩ := ha.int
  obtain ⟨t,rfl⟩ := hb.int
  simpa using wi (s*t)
lemma Whole.neg (ha : Whole a) : Whole (-a) := by
  unfold Whole at *
  rw [AddCircle.coe_neg,ha,neg_zero]
lemma wz : Whole 0 := by simpa using wi 0
lemma wo : Whole 1 := by simpa using wi 1

lemma red_eq : red v = red w ↔ integral (v-w) := by
  simp only [funext_iff,red,integral,Pi.sub_apply,← cz,AddCircle.coe_sub,sub_eq_zero]
lemma red_zero : red v = 0 ↔ integral v := by
  simp only [funext_iff,red,integral,Pi.zero_apply,cz]
lemma ra (x y : V I) : red (x+y) = red x + red y := by
  ext i
  exact AddCircle.coe_add _ _ _
lemma rs (x y : V I) : red (x-y) = red x - red y := by
  ext i
  exact AddCircle.coe_sub _ _ _
lemma rz (s : ℤ) (x : V I) : red ((s : ℚ) • x) = s • red x := by
  funext i
  simp only [red,Pi.smul_apply,smul_eq_mul,← AddCircle.coe_zsmul,zsmul_eq_mul]

lemma intOf (h : ∀ i, Whole (v i)) : integral v := fun i => (h i).int
lemma intAt (h : integral v) (i : I) : Whole (v i) := (cz _).mpr (h i)
lemma intAdd (h : integral v) (k : integral w) : integral (v+w) :=
  intOf fun i => (intAt h i).add (intAt k i)
lemma intSub (h : integral v) (k : integral w) : integral (v-w) :=
  intOf fun i => (intAt h i).sub (intAt k i)
lemma intMul (h : Whole a) (k : integral v) : integral (a • v) :=
  intOf fun i => h.mul (intAt k i)

lemma wholeSum {J : Type} (s : Finset J) (f : J → ℚ) (h : ∀ i, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wz
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable [Fintype I]
lemma intMat (C : Mat I) (h : integral v) : integral (rat C *ᵥ v) :=
  intOf fun i => wholeSum _ _ fun j => (wi (C i j)).mul (intAt h j)

lemma dualInt (C : Mat I) (h : integral v) : isDual C v := intMat C h
lemma dualAdd (h : isDual C v) (k : isDual C w) : isDual C (v+w) := by
  change integral (rat C *ᵥ (v+w))
  rw [mulVec_add]; exact intAdd h k
lemma dualSub (h : isDual C v) (k : isDual C w) : isDual C (v-w) := by
  change integral (rat C *ᵥ (v-w))
  rw [mulVec_sub]; exact intSub h k
lemma dualMul (h : Whole a) (k : isDual C v) : isDual C (a • v) := by
  change integral (rat C *ᵥ (a • v))
  rw [mulVec_smul]; exact intMul h k
omit [Fintype I] in
lemma intZero : integral (0 : V I) := intOf fun _ => wz

lemma pc (C : Mat I) (x y z : V I) : pair C x (y+z) = pair C x y + pair C x z := by
  simp only [pair,mulVec_add,dotProduct_add]
lemma pl (C : Mat I) (x y z : V I) : pair C (x+y) z = pair C x z + pair C y z :=
  add_dotProduct _ _ _
lemma ps (C : Mat I) (x y z : V I) : pair C x (y-z) = pair C x y - pair C x z := by
  simp only [pair,mulVec_sub,dotProduct_sub]
lemma psl (C : Mat I) (x y z : V I) : pair C (x-y) z = pair C x z - pair C y z :=
  sub_dotProduct _ _ _
lemma pm (C : Mat I) (r : ℚ) (x y : V I) : pair C x (r • y) = r * pair C x y := by
  simp only [pair,mulVec_smul,dotProduct_smul,smul_eq_mul]
lemma pml (C : Mat I) (r : ℚ) (x y : V I) : pair C (r • x) y = r * pair C x y := by
  simp only [pair,smul_dotProduct,smul_eq_mul]
lemma pairInt (h : integral v) (k : isDual C w) : Whole (pair C v w) :=
  wholeSum _ _ fun i => (intAt h i).mul (intAt k i)

variable [DecidableEq I]
structure Valid (C : Mat I) : Prop where
  sym : C.transpose = C
  nd : C.det ≠ 0
  ev : ∀ i, Even (C i i)

lemma Valid.comm (D : Valid C) (x y : V I) : pair C x y = pair C y x := by
  have t : (rat C)ᵀ = rat C := by unfold rat; rw [← transpose_map,D.sym]
  unfold pair
  rw [dotProduct_mulVec,← mulVec_transpose,t,dotProduct_comm]

lemma Valid.qa (D : Valid C) (x y : V I) : Q C (x+y) = Q C x + Q C y + pair C x y := by
  simp only [Q,pl,pc,D.comm y x]
  ring
omit [DecidableEq I] in
lemma qs (C : Mat I) (r : ℚ) (x : V I) : Q C (r • x) = r*r*Q C x := by
  rw [Q,pml,pm,Q]; ring

def unitV (i : I) : V I := Pi.single i 1
omit [Fintype I] in
lemma intUnit (i : I) : integral (unitV i) := by
  apply intOf
  intro j
  by_cases h : j = i
  · subst j; simpa [unitV] using wo
  · simpa [unitV,h] using wz

lemma pu (C : Mat I) (i : I) (v : V I) : pair C (unitV i) v = (rat C *ᵥ v) i := by
  simp [pair,unitV]
lemma puu (C : Mat I) (i j : I) : pair C (unitV i) (unitV j) = (C i j : ℚ) := by
  rw [pu]
  simp [rat,unitV,mulVec,dotProduct,Pi.single_apply]

lemma Valid.even (D : Valid C) (hv : integral v) : Whole (Q C v) := by
  have aux (s : Finset I) : integral (∑ i ∈ s, v i • unitV i) ∧
      Whole (Q C (∑ i ∈ s, v i • unitV i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact ⟨intZero,by simpa [Q,pair] using wz⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,D.qa,qs]
      have hu := intMul (intAt hv i) (intUnit i)
      have wu : Whole (Q C (unitV i)) := by
        obtain ⟨z,hz⟩ := D.ev i
        rw [Q,puu,hz,Int.cast_add,add_self_div_two]
        exact wi z
      exact ⟨intAdd hu ih.1,((((intAt hv i).mul (intAt hv i)).mul wu).add ih.2).add
        (pairInt hu (dualInt C ih.1))⟩
  have he : ∑ i, v i • unitV i = v := by
    funext i
    simp [Finset.sum_apply,unitV,Pi.single_apply]
  simpa only [he] using (aux Finset.univ).2

-- Use coordinate residues of dual vectors as the finite group.
def disc (C : Mat I) : AddSubgroup (I → T) where
  carrier := {u | ∃ x, isDual C x ∧ red x = u}
  zero_mem' := ⟨0,dualInt C intZero,red_zero.mpr intZero⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,dualAdd hx hy,ra x y⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨0-x,dualSub (dualInt C intZero) hx,by rw [rs,red_zero.mpr intZero,zero_sub]⟩

def rep (x : disc C) : V I := Classical.choose x.property
omit [DecidableEq I] in
lemma rd (x : disc C) : isDual C (rep x) := (Classical.choose_spec x.property).1
omit [DecidableEq I] in
lemma rr (x : disc C) : red (rep x) = x.val := (Classical.choose_spec x.property).2

def cls (h : isDual C v) : disc C := ⟨red v,v,h,rfl⟩

lemma Valid.fin (D : Valid C) : Finite (disc C) := by
  let U := {t : T | C.det • t = 0}
  have hU : U.Finite := AddCircle.finite_torsion_of_isSMulRegular_int (1 : ℚ) C.det
    (by
      intro x y h
      change C.det • x = C.det • y at h
      rw [zsmul_eq_mul,zsmul_eq_mul] at h
      exact mul_left_cancel₀ (by exact_mod_cast D.nd) h)
  let _ : Finite U := hU
  have ann (u : disc C) : C.det • u.val = 0 := by
    rw [← rr u,← rz,red_zero]
    have h := intMat C.adjugate (show integral (rat C *ᵥ rep u) from rd u)
    have hm : rat C.adjugate * rat C = (C.det : ℚ) • (1 : Matrix I I ℚ) := by
      unfold rat
      rw [← Matrix.map_mul,adjugate_mul]
      ext i j
      change ((C.det * (1 : Mat I) i j : ℤ) : ℚ) = (C.det : ℚ) * (1 : Matrix I I ℚ) i j
      simp [Matrix.one_apply]
    rwa [mulVec_mulVec,hm,smul_mulVec,one_mulVec] at h
  let f : disc C → I → U := fun u i => ⟨u.val i,congrFun (ann u) i⟩
  exact Finite.of_injective f fun u v h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))

lemma Valid.resp (D : Valid C) (hw : isDual C w) (e : red v = red w) :
    (Q C v : T) = ↑(Q C w) := by
  have h := red_eq.mp e
  have he := D.qa (v-w) w
  rw [sub_add_cancel] at he
  rw [he,AddCircle.coe_add,AddCircle.coe_add,show (Q C (v-w) : T) = 0 from D.even h,
    show (pair C (v-w) w : T) = 0 from pairInt h hw,zero_add,add_zero]

def dq (x : disc C) : T := ↑(Q C (rep x))
def db (x y : disc C) : T := ↑(pair C (rep x) (rep y))

lemma Valid.resb (D : Valid C) {x y : disc C} (hx : red v = x.val)
    (hy : red w = y.val) : db x y = ↑(pair C v w) := by
  have hv := red_eq.mp (hx.trans (rr x).symm)
  have hw := red_eq.mp (hy.trans (rr y).symm)
  have dw : isDual C w := by simpa using dualAdd (dualInt C hw) (rd y)
  have e1 : (pair C v w : T) - ↑(pair C (rep x) w) = 0 := by
    rw [← AddCircle.coe_sub,← psl]
    exact pairInt hv dw
  have e2 : (pair C (rep x) w : T) - ↑(pair C (rep x) (rep y)) = 0 := by
    rw [← AddCircle.coe_sub,← ps,D.comm]
    exact pairInt hw (rd x)
  exact ((sub_eq_zero.mp e1).trans (sub_eq_zero.mp e2)).symm

lemma Valid.da (D : Valid C) (x y : disc C) :
    dq (x+y) = dq x + dq y + db x y := by
  have he : red (rep (x+y)) = red (rep x + rep y) := by rw [rr,ra,rr,rr];rfl
  unfold dq db
  rw [D.resp (dualAdd (rd x) (rd y)) he,D.qa,AddCircle.coe_add,AddCircle.coe_add]

def Valid.form (D : Valid C) : Form (disc C) where
  q := dq
  b := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (db x) (by
    intro y z
    rw [D.resb (rr x) (show red (rep y+rep z) = (y+z).val by rw [ra,rr,rr];rfl),
      pc,AddCircle.coe_add]
    rfl)) (by
      intro x y
      ext z
      change db (x+y) z = db x z + db y z
      rw [D.resb (show red (rep x+rep y) = (x+y).val by rw [ra,rr,rr];rfl) (rr z),
        pl,AddCircle.coe_add]
      rfl)
  sym := by intro x y;change db x y = db y x;unfold db;rw [D.comm]
  add := D.da
  scale := by
    intro a x
    have he : red (rep (a • x)) = red ((a : ℚ) • rep x) := by rw [rr,rz,rr];rfl
    unfold dq
    rw [D.resp (dualMul (wi a) (rd x)) he,qs,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul]
  diag := by
    intro x
    change (pair C (rep x) (rep x) : T) = (2 : ℤ) • (Q C (rep x) : T)
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Q]
    norm_num
    congr 1
    ring
  nd := by
    intro x h
    apply Subtype.ext
    rw [← rr x]
    apply red_zero.mpr
    intro i
    have nd : IsUnit (rat C).det := by
      change IsUnit ((Int.castRingHom ℚ).mapMatrix C).det
      rw [← RingHom.map_det,isUnit_iff_ne_zero]
      change (C.det : ℚ) ≠ 0
      exact_mod_cast D.nd
    let y := (rat C)⁻¹ *ᵥ unitV i
    have ey : rat C *ᵥ y = unitV i := by
      unfold y
      rw [mulVec_mulVec,mul_nonsing_inv _ nd,one_mulVec]
    have hy : isDual C y := show integral (rat C *ᵥ y) from ey.symm ▸ intUnit i
    have eq : db x (cls hy) = 0 := h _
    rw [D.resb (rr x) (show red y = (cls hy).val from rfl),pair,ey] at eq
    apply (cz _).mp
    simpa [unitV] using eq

lemma Valid.formQ (D : Valid C) {x : disc C} (hv : isDual C v) (h : red v = x.val) :
    D.form.q x = ↑(Q C v) := D.resp hv ((rr x).trans h.symm)

lemma Valid.formB (D : Valid C) {x y : disc C} (hx : red v = x.val)
    (hy : red w = y.val) : D.form.b x y = ↑(pair C v w) := D.resb hx hy

lemma Valid.descend (D : Valid C) (f : V I → V I)
    (hd : ∀ x, isDual C x → isDual C (f x))
    (hr : ∀ x y, isDual C x → isDual C y → red x = red y → red (f x) = red (f y))
    (ha : ∀ x y, isDual C x → isDual C y → red (f (x+y)) = red (f x + f y))
    (hq : ∀ x, isDual C x → (Q C (f x) : T) = ↑(Q C x)) :
    ∃ g : disc C →+ disc C, Pres D.form g ∧
      ∀ x (hx : isDual C x), (g (cls hx)).val = red (f x) := by
  let g : disc C → disc C := fun x => cls (hd _ (rd x))
  have add : ∀ x y, g (x+y) = g x + g y := by
    intro x y
    apply Subtype.ext
    change red (f (rep (x+y))) = red (f (rep x)) + red (f (rep y))
    rw [hr _ _ (rd _) (dualAdd (rd x) (rd y)) (by rw [rr,ra,rr,rr];rfl),
      ha _ _ (rd x) (rd y),ra]
  refine ⟨AddMonoidHom.mk' g add,?_,?_⟩
  · intro x
    change D.form.q (g x) = _
    rw [D.formQ (hd _ (rd x)) (show red _ = (g x).val from rfl),hq _ (rd x)]
    rfl
  · intro x hx
    exact hr _ _ (rd (cls hx)) hx (rr _)

structure Lift (C : Mat I) where
  f : V I →ₗ[ℚ] V I
  exactQ : ∀ x, Q C (f x) = Q C x
  dual : ∀ x, isDual C x → isDual C (f x)
  ints : ∀ x, integral x → integral (f x)

omit [DecidableEq I] in
lemma Lift.congr (R : Lift C) {x y} (he : red x = red y) : red (R.f x) = red (R.f y) := by
  rw [red_eq,← map_sub]
  exact R.ints _ (red_eq.mp he)

def Lift.times (R S : Lift C) : Lift C where
  f := R.f.comp S.f
  exactQ x := (R.exactQ _).trans (S.exactQ x)
  dual x hx := R.dual _ (S.dual x hx)
  ints x hx := R.ints _ (S.ints x hx)

def Lift.id (C : Mat I) : Lift C where
  f := LinearMap.id
  exactQ _ := rfl
  dual _ h := h
  ints _ h := h

def Reach (D : Valid C) (f g : disc C →+ disc C) :=
  Pres D.form g ∧ ∃ R : Lift C, ∀ x (hx : isDual C x), red (R.f x) = (g (f (cls hx))).val

lemma advance (D : Valid C) {f g : disc C →+ disc C} (hg : Reach D f g) (R : Lift C) :
    ∃ h, Reach D f h ∧ ∀ (x : disc C) (v : V I), isDual C v →
      red v = (g x).val → (h x).val = red (R.f v) := by
  obtain ⟨k,pk,hk⟩ := D.descend R.f R.dual (fun _ _ _ _ => R.congr)
    (fun x y _ _ => by rw [map_add]) (fun x _ => by rw [R.exactQ])
  have act : ∀ (x : disc C) (v : V I), isDual C v →
      red v = (g x).val → (k (g x)).val = red (R.f v) := by
    intro x v hv e
    have eq : cls hv = g x := Subtype.ext e
    rw [← eq,hk]
  obtain ⟨p,S,hs⟩ := hg
  exact ⟨k.comp g,⟨fun x => (pk _).trans (p x),R.times S,
    fun x hx => (act _ _ (S.dual x hx) (hs x hx)).symm⟩,act⟩

lemma Lift.matrix (D : Valid C) (R : Lift C) :
    ∃ W : Mat I, (W.det = 1 ∨ W.det = -1) ∧ Wᵀ * C * W = C ∧
      ∀ x, rat W *ᵥ x = R.f x := by
  choose c hc using fun i j => R.ints _ (intUnit j) i
  let W : Mat I := Matrix.of c
  have act : ∀ x, rat W *ᵥ x = R.f x := by
    intro x
    have h : ∑ i, x i • unitV i = x := by
      funext i; simp [Finset.sum_apply,unitV,Pi.single_apply]
    calc
      _ = ∑ i, x i • R.f (unitV i) := by
        funext i
        simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc]
        exact Finset.sum_congr rfl fun j _ => mul_comm (c i j : ℚ) (x j)
      _ = _ := by simpa only [map_sum,map_smul] using congrArg R.f h
  have eq (x y : V I) : pair C (R.f x) (R.f y) = pair C x y := by
    have h := R.exactQ (x+y)
    rw [map_add,D.qa,D.qa,R.exactQ,R.exactQ] at h
    exact add_left_cancel h
  have iso : Wᵀ * C * W = C := by
    ext i j
    have e := eq (unitV i) (unitV j)
    rw [← act,← act] at e
    have k : pair (Wᵀ * C * W) (unitV i) (unitV j) = pair C (unitV i) (unitV j) := by
      unfold pair rat
      rw [Matrix.map_mul,Matrix.map_mul,transpose_map,← mulVec_mulVec,← mulVec_mulVec,
        dotProduct_mulVec,vecMul_transpose]
      exact e
    rw [puu,puu] at k
    exact_mod_cast k
  have det := congrArg Matrix.det iso
  rw [det_mul,det_mul,det_transpose] at det
  have s : W.det ^ 2 = 1 := mul_right_cancel₀ D.nd (by
    linear_combination det)
  exact ⟨W,sq_eq_one_iff.mp s,iso,act⟩
end Lattice

section Construction
variable {I : Type} [Fintype I] [DecidableEq I] {C : Mat I}

structure Plane (C : Mat I) where
  e : V I
  f : V I
  ie : integral e
  jf : integral f
  qe : Q C e = 0
  qf : Q C f = 0
  ef : pair C e f = 1

omit [DecidableEq I] in
lemma multi {v : V I} {u : disc C} (hu : m • u = 0) (hv : red v = u.val) :
    integral ((m : ℚ) • v) := by
  rw [← red_zero,rz,hv]
  exact congrArg Subtype.val hu

omit [Fintype I] [DecidableEq I] in
lemma scaleInt {a : ℚ} {v : V I} (h : integral ((m : ℚ) • v)) (ha : Whole a) :
    integral ((m*a) • v) := by rw [mul_comm,mul_smul]; exact intMul ha h

lemma divided (hm : m ≠ 0) {s : ℤ} {a : ℚ} (h : (a : T) = s • fr m) :
    ∃ k : ℤ, (m : ℚ)*a = (s : ℚ) + m*k := by
  unfold fr at h
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,← sub_eq_zero,← AddCircle.coe_sub,cz] at h
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [← hk]
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  field_simp
  ring

omit [Fintype I] [DecidableEq I] in
lemma scaledRed {v : V I} (av : integral ((m : ℚ) • v)) (hm : m ≠ 0)
    {s : ℤ} {a : ℚ} (h : (a : T) = s • fr m) :
    red (((m : ℚ)*a) • v) = s • red v := by
  obtain ⟨k,hk⟩ := divided hm h
  rw [hk,add_smul,ra,rz,red_zero.mpr (scaleInt av (wi k)),add_zero]

variable (D : Valid C) (U : Plane C)

lemma shadow (D : Valid C) (U : Plane C) (u : disc C) :
    ∃ v : V I, isDual C v ∧ red v = u.val ∧ pair C v U.e = 0 ∧ pair C v U.f = 0 := by
  let y := rep u
  have a := pairInt U.ie (rd u)
  have b := pairInt U.jf (rd u)
  have h := intAdd (intMul b U.ie) (intMul a U.jf)
  refine ⟨y-_,dualSub (rd u) (dualInt C h),by rw [rs,red_zero.mpr h,sub_zero];exact rr _,?_,?_⟩
  · have he := U.qe
    unfold Q at he
    unfold y
    rw [psl,pl,pml,pml,D.comm U.f U.e,U.ef,D.comm (rep u) U.e]
    linarith [congrArg (fun r => pair C U.f (rep u) * r) (div_eq_zero_iff.mp he |>.resolve_right (by norm_num))]
  · have hf := U.qf
    unfold Q at hf
    unfold y
    rw [psl,pl,pml,pml,U.ef,D.comm (rep u) U.f]
    linarith [congrArg (fun r => pair C U.e (rep u) * r) (div_eq_zero_iff.mp hf |>.resolve_right (by norm_num))]

lemma coeffInt (D : Valid C) {v x : V I} (av : integral ((m : ℚ) • v)) (hx : isDual C x) :
    Whole ((m : ℚ) * pair C x v) := by
  rw [D.comm,← pml]
  exact pairInt av hx

set_option maxHeartbeats 1600000 in
lemma eichLift (D : Valid C) (U : Plane C) {u w : disc C}
    (hm : m ≠ 0) (au : m • u = 0) (aw : m • w = 0)
    (qu : D.form.q u = 0) (uw : D.form.b u w = 0)
    (c : ℤ) (cw : D.form.q w = c • fr m) :
    ∃ R : Lift C, ∀ (x : disc C) (a b : ℤ), D.form.b x u = a • fr m →
      D.form.b x w = b • fr m →
      red (R.f (rep x)) = (x + a • w - (b+c*a) • u : disc C).val := by
  obtain ⟨v,hv,rv,ve,vf⟩ := shadow D U u
  obtain ⟨z,hz,rz',ze,zf⟩ := shadow D U w
  rw [D.formQ hv rv] at qu
  rw [D.formB rv rz'] at uw
  rw [D.formQ hz rz'] at cw
  let p := v + (U.e + (-Q C v) • U.f)
  let q := z + (-pair C v z) • U.f
  have iv := intAdd U.ie (intMul (Whole.neg qu) U.jf)
  have iz := intMul (Whole.neg uw) U.jf
  have dp : isDual C p := dualAdd hv (dualInt C iv)
  have dq' : isDual C q := dualAdd hz (dualInt C iz)
  have rp : red p = u.val := by unfold p;rw [ra,rv,red_zero.mpr iv,add_zero]
  have rq : red q = w.val := by unfold q;rw [ra,rz',red_zero.mpr iz,add_zero]
  have ap := multi au rp
  have aq := multi aw rq
  have qp : Q C p = 0 := by
    unfold p
    simp only [D.qa,qs,pc,pm,ve,vf,U.ef,U.qe,U.qf]
    ring
  have qq : Q C q = Q C z := by
    unfold q
    rw [D.qa,qs,pm,U.qf,zf]
    ring
  have pq : pair C p q = 0 := by
    have ff : pair C U.f U.f = 0 := by have h := U.qf; unfold Q at h; linarith
    unfold p q
    simp only [pl,pc,pm,pml,vf,U.ef,ff,D.comm U.f z,zf,D.comm U.e z]
    rw [ze]
    ring
  let l := (m : ℚ) * Q C q
  obtain ⟨k,hk⟩ := divided hm cw
  have lk : l = (c : ℚ) + m*k := by unfold l; rw [qq,hk]
  have il : Whole l := by rw [lk];exact (wi c).add ((wi m).mul (wi k))
  let Tm : V I →ₗ[ℚ] V I :=
    { toFun := fun x => x + ((m : ℚ)*pair C x p) • q -
          ((m : ℚ)*pair C x q + l*((m : ℚ)*pair C x p)) • p
      map_add' := by intro x y; simp only [pl]; module
      map_smul' := by intro a x; simp only [pml,RingHom.id_apply]; module }
  have eq (x : V I) : Q C (Tm x) = Q C x := by
    change Q C (x + ((m : ℚ)*pair C x p) • q -
          ((m : ℚ)*pair C x q + l*((m : ℚ)*pair C x p)) • p) = _
    rw [sub_eq_add_neg,← neg_smul]
    simp only [D.qa,qs,pl,pml,pm,D.comm q p,pq,qp,l]
    ring
  have du (x : V I) (hx : isDual C x) : isDual C (Tm x) :=
    dualSub (dualAdd hx (dualMul (coeffInt D ap hx) dq'))
      (dualMul ((coeffInt D aq hx).add (il.mul (coeffInt D ap hx))) dp)
  have it (x : V I) (hx : integral x) : integral (Tm x) := by
    change integral (x + ((m : ℚ)*pair C x p) • q -
          ((m : ℚ)*pair C x q + l*((m : ℚ)*pair C x p)) • p)
    rw [add_smul,mul_smul l]
    exact intSub (intAdd hx (scaleInt aq (pairInt hx dp)))
      (intAdd (scaleInt ap (pairInt hx dq')) (intMul il (scaleInt ap (pairInt hx dp))))
  refine ⟨⟨Tm,eq,du,it⟩,?_⟩
  intro x a b ha hb
  rw [D.formB (rr x) rp] at ha
  rw [D.formB (rr x) rq] at hb
  have lp : red ((l*((m : ℚ)*pair C (rep x) p)) • p) = (c*a) • u.val := by
    rw [lk,add_mul,add_smul,ra,mul_smul (c : ℚ),rz,scaledRed ap hm ha,rp,
      mul_assoc (m : ℚ),red_zero.mpr (scaleInt ap ((wi k).mul (coeffInt D ap (rd x)))),
      add_zero,mul_smul]
  change red (rep x + ((m : ℚ)*pair C (rep x) p) • q -
    ((m : ℚ)*pair C (rep x) q + l*((m : ℚ)*pair C (rep x) p)) • p) =
      x.val + a • w.val - (b+c*a) • u.val
  rw [rs,ra,rr,scaledRed aq hm ha,rq,add_smul,ra,scaledRed ap hm hb,rp,lp,add_smul]

lemma halve {s : ℤ} {q : ℚ} (qn : ¬ Whole q) (qh : Whole (2*q)) (h : Whole (s*q)) :
    Whole ((s : ℚ) / 2) := by
  have ev : 2 ∣ s := by
    have h2 : (2 : ℤ) • (q : T) = 0 := by
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_ofNat];exact qh
    by_contra no
    apply qn
    unfold Whole
    rw [← odd_action h2 no,← AddCircle.coe_zsmul,zsmul_eq_mul]
    exact h
  obtain ⟨k,rfl⟩ := ev
  rw [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  exact wi k

-- Rescale the two factors when the scaled half-norm is not integral.
lemma factors (m t : ℤ) (q h : ℚ) (ih : Whole h)
    (cond : (m : ℚ)*h - m*t*q = 1) (q2 : Whole (2*(m*q))) (qm : Whole (m*(m*q))) :
    ∃ a b c d : ℚ, Whole a ∧ Whole b ∧ Whole c ∧ Whole d ∧
      ∀ A B : ℚ, (t*(a*A+b*B)-m*(c*A+d*B)) *
        (h*(a*A+b*B)-m*q*(c*A+d*B)) = A*B := by
  by_cases qi : Whole ((m : ℚ)*q)
  · refine ⟨-(m*q),m,-h,t,qi.neg,wi m,ih.neg,wi t,?_⟩
    intro A B
    have eq : (t : ℚ)*(-(m*q)*A+m*B)-m*(-h*A+t*B) = A := by
      linear_combination A*cond
    rw [eq]
    congr 1
    linear_combination B*cond
  have qt : Whole ((t : ℚ)*(m*q)) := by
    rw [show (t : ℚ)*(m*q) = m*h-1 by linarith]
    exact ((wi m).mul ih).sub wo
  refine ⟨-(2*(m*q)),(m : ℚ)/2,-(2*h),(t : ℚ)/2,q2.neg,halve qi q2 qm,
    ((show Whole 2 by simpa using wi 2).mul ih).neg,halve qi q2 qt,?_⟩
  intro A B
  have eq : (t : ℚ)*(-(2*(m*q))*A+m/2*B)-m*(-(2*h)*A+t/2*B) = 2*A := by
    linear_combination 2*A*cond
  rw [eq]
  linear_combination A*B*cond

lemma binary (m t h q A B r l y : ℚ) (cond : m*h - m*t*q = 1)
    (base : (t*r-m*l)*(h*r-m*q*l) = A*B) :
    (r+m*y)*(r*t*h-l*(1+2*m*t*q)-t*h*(m*y)) - A*B +
      (m*l+t*(m*y))*y + (m*l+t*(m*y))*(m*l+t*(m*y))*q = 0 := by
  linear_combination base + (r*l - t*m*y^2)*cond

lemma Plane.extendQ (D : Valid C) (U : Plane C) {v : V I}
    (ve : pair C v U.e = 0) (vf : pair C v U.f = 0) (x : V I) (a b c : ℚ) :
    Q C (x + (a - pair C x U.f) • U.e + (b - pair C x U.e) • U.f + c • v) =
    Q C x + (a*b - pair C x U.f * pair C x U.e + c*pair C x v + c*c*Q C v) := by
  simp only [D.qa,qs,pl,pm,pml,U.qe,U.qf,U.ef,D.comm U.e v,D.comm U.f v,ve,vf]
  ring

set_option maxHeartbeats 2400000 in
lemma cyclicLift (D : Valid C) (U : Plane C) {u : disc C}
    (hm : m ≠ 0) (au : m • u = 0) (t : ℤ) (ht : t • D.form.q u = -fr m) :
    ∃ R : Lift C, ∀ (x : disc C) (s : ℤ), D.form.b x u = s • fr m →
      red (R.f (rep x)) = (x + (t*s) • u : disc C).val := by
  obtain ⟨v,hv,rv,ve,vf⟩ := shadow D U u
  have av := multi au rv
  rw [D.formQ hv rv,← AddCircle.coe_zsmul,zsmul_eq_mul,eq_neg_iff_add_eq_zero,fr,
    ← AddCircle.coe_add,cz] at ht
  obtain ⟨j,hj⟩ := ht
  let h : ℚ := j
  have ih : Whole h := wi j
  have cond : (m : ℚ)*h - m*t*Q C v = 1 := by
    unfold h
    rw [← hj]
    have mn : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    field_simp
    ring
  have q2 : Whole (2*(m*Q C v)) := by
    have hv' := pairInt av hv
    rw [pml] at hv'
    rw [Q,show 2*((m : ℚ)*(pair C v v / 2)) = m*pair C v v by ring]
    exact hv'
  have qm : Whole (m*(m*Q C v)) := by rw [← mul_assoc,← qs];exact D.even av
  obtain ⟨a,b,c,d,ia,ib,ic,id',base⟩ := factors m t (Q C v) h ih cond q2 qm
  let A := fun x => pair C x U.f
  let B := fun x => pair C x U.e
  let r := fun x => a*A x+b*B x
  let l := fun x => c*A x+d*B x
  let y := fun x => (m : ℚ)*pair C x v
  let s := fun x => r x*t*h-l x*(1+2*(m*Q C v)*t)-t*h*y x
  let Tm : V I →ₗ[ℚ] V I :=
    { toFun := fun x => x + (r x+y x-A x) • U.e + (s x-B x) • U.f +
          ((m : ℚ)*l x+t*y x) • v
      map_add' := by intro x z; simp only [r,l,s,A,B,y,pl]; module
      map_smul' := by intro k x; simp only [r,l,s,A,B,y,pml,RingHom.id_apply]; module }
  have eq (x : V I) : Q C (Tm x) = Q C x := by
    change Q C (x + (r x+y x-A x) • U.e + (s x-B x) • U.f +
      ((m : ℚ)*l x+t*y x) • v) = _
    rw [U.extendQ D ve vf]
    apply add_eq_left.mpr
    have aux := binary m t h (Q C v) (A x) (B x) (r x) (l x) (pair C x v) cond (base _ _)
    unfold s y
    rw [show 2*((m : ℚ)*Q C v)*t = 2*m*t*Q C v by ring]
    exact aux
  have parts (x : V I) (hx : isDual C x) :
      integral ((r x+y x-A x) • U.e) ∧ integral ((s x-B x) • U.f) ∧
      integral (((m : ℚ)*l x) • v) := by
    have iA : Whole (A x) := by unfold A;rw [D.comm];exact pairInt U.jf hx
    have iB : Whole (B x) := by unfold B;rw [D.comm];exact pairInt U.ie hx
    have ir : Whole (r x) := (ia.mul iA).add (ib.mul iB)
    have il : Whole (l x) := (ic.mul iA).add (id'.mul iB)
    have iy : Whole (y x) := coeffInt D av hx
    have is' : Whole (s x) := (((ir.mul (wi t)).mul ih).sub
      (il.mul (wo.add (q2.mul (wi t))))).sub (((wi t).mul ih).mul iy)
    exact ⟨intMul ((ir.add iy).sub iA) U.ie,intMul (is'.sub iB) U.jf,scaleInt av il⟩
  have action (x : V I) (hx : isDual C x) :
      ∃ z, integral z ∧ Tm x = x + z + ((t : ℚ)*y x) • v := by
    obtain ⟨h1,h2,h3⟩ := parts x hx
    refine ⟨_,intAdd (intAdd h1 h2) h3,?_⟩
    change x + (r x+y x-A x) • U.e + (s x-B x) • U.f +
      ((m : ℚ)*l x+t*y x) • v = _
    rw [add_smul];abel
  have du (x : V I) (hx : isDual C x) : isDual C (Tm x) := by
    obtain ⟨z,hz,ez⟩ := action x hx
    rw [ez]
    exact dualAdd (dualAdd hx (dualInt C hz)) (dualMul ((wi t).mul (coeffInt D av hx)) hv)
  have it (x : V I) (hx : integral x) : integral (Tm x) := by
    obtain ⟨z,hz,ez⟩ := action x (dualInt C hx)
    rw [ez,mul_smul]
    exact intAdd (intAdd hx hz) (intMul (wi t) (scaleInt av (pairInt hx hv)))
  refine ⟨⟨Tm,eq,du,it⟩,?_⟩
  intro x k hk
  rw [D.formB (rr x) rv] at hk
  obtain ⟨z,hz,ez⟩ := action _ (rd x)
  change red (Tm (rep x)) = x.val + (t*k) • u.val
  rw [ez,ra,ra,rr,red_zero.mpr hz,add_zero,mul_smul,rz]
  unfold y
  rw [scaledRed av hm hk,rv,mul_smul]

lemma allSteps (D : Valid C) (U : Plane C) (f : disc C →+ disc C) :
    Steps D.form ⊤ (Reach D f) where
  iso h := h.1
  stable _ := by intros; trivial
  reflect := by
    intro g hg m u hm _ au t ht
    obtain ⟨R,hr⟩ := cyclicLift D U hm au t ht
    obtain ⟨k,pk,hk⟩ := advance D hg R
    exact ⟨k,pk,fun x a ha => Subtype.ext
      ((hk x _ (rd _) (rr _)).trans (hr _ a ha))⟩
  eich := by
    intro g hg m u w hm _ _ au aw qu uw c cw
    obtain ⟨R,hr⟩ := eichLift D U hm au aw qu uw c cw
    obtain ⟨k,pk,hk⟩ := advance D hg R
    exact ⟨k,pk,fun x a b ha hb => Subtype.ext
      ((hk x _ (rd _) (rr _)).trans (hr _ a b ha hb))⟩

omit [DecidableEq I] in
lemma normPair (C : Mat I) (x : V I) : OMA.S_mo_415975.norm C x = pair C x x := by
  simp only [OMA.S_mo_415975.norm,pair,dotProduct,mulVec,rat,Matrix.map_apply,
    Int.coe_castRingHom,Finset.mul_sum,mul_assoc]

-- Start with the inverse action so that reduction to the identity
-- constructs a lift in the requested direction.
lemma solve (D : Valid C) (U : Plane C) (f : V I → V I) (hf : IsDiscriminantIsometry C f) :
    ∃ W : Mat I, (W.det = 1 ∨ W.det = -1) ∧ Wᵀ * C * W = C ∧
      ∀ x, isDual C x → integral (rat W *ᵥ x - f x) := by
  obtain ⟨hd,he,ha,_,hq⟩ := hf
  obtain ⟨p,hp,ep⟩ := D.descend f hd
    (fun x y hx hy e => red_eq.mpr ((he x y hx hy).mpr (red_eq.mp e)))
    (fun x y hx hy => red_eq.mpr (ha x y hx hy)) (by
      intro x hx
      obtain ⟨z,hz⟩ := hq x hx
      rw [normPair,normPair] at hz
      rw [← sub_eq_zero,← AddCircle.coe_sub,cz]
      exact ⟨z,by unfold Q;linarith⟩)
  let _ : Finite (disc C) := D.fin
  let E := AddEquiv.ofBijective p ⟨hp.inj,Finite.surjective_of_injective hp.inj⟩
  have inv : Reach D p E.symm.toAddMonoidHom := by
    refine ⟨?_,Lift.id C,?_⟩
    · intro x
      change D.form.q (E.symm x) = _
      exact (hp (E.symm x)).symm.trans (congrArg D.form.q (E.apply_symm_apply x))
    · intro x hx
      change red x = (E.symm (E (cls hx))).val
      rw [E.symm_apply_apply]
      rfl
  obtain ⟨_,R,hr⟩ := generation (allSteps D U p) inv
  obtain ⟨W,hw,ew,act⟩ := Lift.matrix D R
  refine ⟨W,hw,ew,?_⟩
  intro x hx
  rw [act,← red_eq,hr x hx]
  exact ep x hx

end Construction

variable {n : ℕ}
lemma gramValid (B : Mat (Fin n)) (hs : Bᵀ = B) (hn : B.det ≠ 0)
    (he : ∀ i, Even (B i i)) : Valid (gram B) where
  sym := by
    have h : (!![0,1;1,0] : Mat (Fin 2))ᵀ = !![0,1;1,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [OMA.S_mo_415975.gram,fromBlocks_transpose,h,hs,transpose_zero]
  nd := by
    rw [OMA.S_mo_415975.gram,det_fromBlocks_zero₂₁]
    exact mul_ne_zero (by norm_num [det_fin_two]) hn
  ev := by
    rintro (i|i)
    · fin_cases i <;> exact ⟨0,rfl⟩
    · exact he i

def gramPlane (B : Mat (Fin n)) : Plane (gram B) where
  e := unitV (.inl 0)
  f := unitV (.inl 1)
  ie := intUnit _
  jf := intUnit _
  qe := by rw [Q,puu];change ((0 : ℤ) : ℚ) / 2 = 0;norm_num
  qf := by rw [Q,puu];change ((0 : ℤ) : ℚ) / 2 = 0;norm_num
  ef := by rw [puu];change ((1 : ℤ) : ℚ) = 1;norm_num

end
end Mo415975Proof

theorem OMA.solution : type_of% @OMA.S_mo_415975.main := by
  intro n B hs hn he f hf
  exact Mo415975Proof.solve (Mo415975Proof.gramValid B hs hn he)
    (Mo415975Proof.gramPlane B) f hf
