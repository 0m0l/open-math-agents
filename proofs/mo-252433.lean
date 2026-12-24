import OMAStatements.S_mo_252433

section
open CategoryTheory
namespace OMAX
universe u v w

/-- a strict (2,1)-category, 2-cells untyped, composition total with junk -/
structure Cells (O : Type u) [Category.{v} O] where
  C : O → O → Type w
  s {x y : O} : C x y → (x ⟶ y)
  t {x y : O} : C x y → (x ⟶ y)
  i {x y : O} : (x ⟶ y) → C x y
  v {x y : O} : C x y → C x y → C x y
  n {x y : O} : C x y → C x y
  L {w x y : O} : (w ⟶ x) → C x y → C w y
  R {x y z : O} : C x y → (y ⟶ z) → C x z
  s_i {x y : O} (f : x ⟶ y) : s (i f) = f
  t_i {x y : O} (f : x ⟶ y) : t (i f) = f
  s_v {x y : O} (a b : C x y) (h : t a = s b) : s (v a b) = s a
  t_v {x y : O} (a b : C x y) (h : t a = s b) : t (v a b) = t b
  s_n {x y : O} (a : C x y) : s (n a) = t a
  t_n {x y : O} (a : C x y) : t (n a) = s a
  v_assoc {x y : O} (a b c : C x y) (h : t a = s b) (h' : t b = s c) : v (v a b) c = v a (v b c)
  i_v {x y : O} (a : C x y) : v (i (s a)) a = a
  v_i {x y : O} (a : C x y) : v a (i (t a)) = a
  n_v {x y : O} (a : C x y) : v (n a) a = i (t a)
  v_n {x y : O} (a : C x y) : v a (n a) = i (s a)
  s_L {w x y : O} (f : w ⟶ x) (a : C x y) : s (L f a) = f ≫ s a
  t_L {w x y : O} (f : w ⟶ x) (a : C x y) : t (L f a) = f ≫ t a
  s_R {x y z : O} (a : C x y) (g : y ⟶ z) : s (R a g) = s a ≫ g
  t_R {x y z : O} (a : C x y) (g : y ⟶ z) : t (R a g) = t a ≫ g
  L_i {w x y : O} (f : w ⟶ x) (g : x ⟶ y) : L f (i g) = i (f ≫ g)
  R_i {x y z : O} (f : x ⟶ y) (g : y ⟶ z) : R (i f) g = i (f ≫ g)
  L_v {w x y : O} (f : w ⟶ x) (a b : C x y) (h : t a = s b) : L f (v a b) = v (L f a) (L f b)
  R_v {x y z : O} (a b : C x y) (g : y ⟶ z) (h : t a = s b) : R (v a b) g = v (R a g) (R b g)
  L_id {x y : O} (a : C x y) : L (𝟙 x) a = a
  R_id {x y : O} (a : C x y) : R a (𝟙 y) = a
  L_comp {w w' x y : O} (f : w ⟶ w') (g : w' ⟶ x) (a : C x y) : L (f ≫ g) a = L f (L g a)
  R_comp {x y z z' : O} (a : C x y) (f : y ⟶ z) (g : z ⟶ z') : R a (f ≫ g) = R (R a f) g
  L_R {w x y z : O} (f : w ⟶ x) (a : C x y) (g : y ⟶ z) : L f (R a g) = R (L f a) g
  inter {x y z : O} (a : C x y) (b : C y z) : v (R a (s b)) (L (t a) b) = v (L (s a) b) (R a (t b))

namespace Cells
variable {O : Type u} [Category.{v} O] (S : Cells.{u,v,w} O)

section
@[simp] lemma s_i' {x y : O} (f : x ⟶ y) : S.s (S.i f) = f := S.s_i f
@[simp] lemma t_i' {x y : O} (f : x ⟶ y) : S.t (S.i f) = f := S.t_i f
@[simp] lemma s_n' {x y : O} (a : S.C x y) : S.s (S.n a) = S.t a := S.s_n a
@[simp] lemma t_n' {x y : O} (a : S.C x y) : S.t (S.n a) = S.s a := S.t_n a
@[simp] lemma s_L' {w x y : O} (f : w ⟶ x) (a : S.C x y) : S.s (S.L f a) = f ≫ S.s a := S.s_L f a
@[simp] lemma t_L' {w x y : O} (f : w ⟶ x) (a : S.C x y) : S.t (S.L f a) = f ≫ S.t a := S.t_L f a
@[simp] lemma s_R' {x y z : O} (a : S.C x y) (g : y ⟶ z) : S.s (S.R a g) = S.s a ≫ g := S.s_R a g
@[simp] lemma t_R' {x y z : O} (a : S.C x y) (g : y ⟶ z) : S.t (S.R a g) = S.t a ≫ g := S.t_R a g
@[simp] lemma L_i' {w x y : O} (f : w ⟶ x) (g : x ⟶ y) : S.L f (S.i g) = S.i (f ≫ g) := S.L_i f g
@[simp] lemma R_i' {x y z : O} (f : x ⟶ y) (g : y ⟶ z) : S.R (S.i f) g = S.i (f ≫ g) := S.R_i f g
end

lemma cancel_left {x y : O} {a b b' : S.C x y} (h : S.t a = S.s b) (h' : S.t a = S.s b')
    (e : S.v a b = S.v a b') : b = b' := by
  have := congrArg (S.v (S.n a)) e
  rwa [← S.v_assoc _ _ _ (by simp) h, ← S.v_assoc _ _ _ (by simp) h', S.n_v, h, S.i_v, ← h, h', S.i_v] at this

lemma cancel_right {x y : O} {a a' b : S.C x y} (h : S.t a = S.s b) (h' : S.t a' = S.s b)
    (e : S.v a b = S.v a' b) : a = a' := by
  have := congrArg (fun z => S.v z (S.n b)) e
  rwa [S.v_assoc _ _ _ h (by simp), S.v_assoc _ _ _ h' (by simp), S.v_n, ← h, S.v_i, h, ← h', S.v_i] at this

lemma eq_n {x y : O} {a b : S.C x y} (h : S.t a = S.s b) (e : S.v a b = S.i (S.s a)) : b = S.n a :=
  S.cancel_left h (by simp) (by rw [e, S.v_n])

lemma n_n {x y : O} (a : S.C x y) : S.n (S.n a) = a :=
  (S.eq_n (by simp) (by rw [S.n_v]; simp)).symm

lemma n_i {x y : O} (f : x ⟶ y) : S.n (S.i f) = S.i f :=
  (S.eq_n (by simp) (by simpa using S.i_v (S.i f))).symm

lemma L_n {w x y : O} (f : w ⟶ x) (a : S.C x y) : S.L f (S.n a) = S.n (S.L f a) :=
  S.eq_n (by simp) (by rw [← S.L_v _ _ _ (by simp), S.v_n]; simp)

lemma R_n {x y z : O} (a : S.C x y) (g : y ⟶ z) : S.R (S.n a) g = S.n (S.R a g) :=
  S.eq_n (by simp) (by rw [← S.R_v _ _ _ (by simp), S.v_n]; simp)

/-- identity cells -/
def Is {x y : O} (a : S.C x y) : Prop := a = S.i (S.s a)

lemma is_i {x y : O} (f : x ⟶ y) : S.Is (S.i f) := by simp [Is]
variable {S}
lemma Is.st {x y : O} {a : S.C x y} (h : S.Is a) : S.t a = S.s a := by
  unfold Is at h; rw [h]; simp
lemma Is.v_left {x y : O} {a b : S.C x y} (h : S.Is a) (e : S.t a = S.s b) : S.v a b = b := by
  have := h.st; unfold Is at h; rw [h, ← this, e, S.i_v]
lemma Is.v_right {x y : O} {a b : S.C x y} (h : S.Is b) (e : S.t a = S.s b) : S.v a b = a := by
  unfold Is at h; rw [h, ← e, S.v_i]
lemma Is.n {x y : O} {a : S.C x y} (h : S.Is a) : S.Is (S.n a) := by
  unfold Is at h; rw [h, n_i]; exact is_i _ _
lemma Is.L {w x y : O} {a : S.C x y} (h : S.Is a) (f : w ⟶ x) : S.Is (S.L f a) := by
  unfold Is at h; rw [h, L_i]; exact is_i _ _
lemma Is.R {x y z : O} {a : S.C x y} (h : S.Is a) (g : y ⟶ z) : S.Is (S.R a g) := by
  unfold Is at h; rw [h, R_i]; exact is_i _ _
lemma Is.v {x y : O} {a b : S.C x y} (h : S.Is a) (h' : S.Is b) (e : S.t a = S.s b) : S.Is (S.v a b) := by
  rw [h.v_left e]; exact h'
lemma Is.eq {x y : O} {a b : S.C x y} (h : S.Is a) (h' : S.Is b) (e : S.s a = S.s b) : a = b := by
  unfold Is at h h'; rw [h, h', e]
variable (S)

/-- 1-cells that are equivalences -/
def Eqv {x y : O} (f : x ⟶ y) : Prop :=
  ∃ g : y ⟶ x, (∃ a : S.C x x, S.s a = 𝟙 x ∧ S.t a = f ≫ g) ∧ ∃ b : S.C y y, S.s b = 𝟙 y ∧ S.t b = g ≫ f

variable {S}
lemma faithR {x y z : O} {f : y ⟶ z} {g : z ⟶ y} {a : S.C y y} (h1 : S.s a = 𝟙 y) (h2 : S.t a = f ≫ g)
    {p q : S.C x y} (hs : S.s p = S.s q) (ht : S.t p = S.t q) (e : S.R p f = S.R q f) : p = q := by
  have hp := S.inter p a
  have hq := S.inter q a
  rw [h1, h2, S.R_id] at hp hq
  rw [S.R_comp, e, hs, ← S.R_comp, ← hq, ht] at hp
  exact S.cancel_right (by simp [h1, ht]) (by simp [h1]) hp

lemma faithL {x y z : O} {f : x ⟶ y} {g : y ⟶ x} {a : S.C y y} (h1 : S.s a = 𝟙 y) (h2 : S.t a = g ≫ f)
    {p q : S.C y z} (hs : S.s p = S.s q) (ht : S.t p = S.t q) (e : S.L f p = S.L f q) : p = q := by
  have hp := S.inter a p
  have hq := S.inter a q
  rw [h1, h2, S.L_id] at hp hq
  rw [S.L_comp, e, ht, ← S.L_comp, hs, hq] at hp
  exact (S.cancel_right (by simp [h1]) (by simp [h1, ht]) hp).symm

lemma Eqv.faithR {x y z : O} {f : y ⟶ z} (hf : S.Eqv f)
    {p q : S.C x y} (hs : S.s p = S.s q) (ht : S.t p = S.t q) (e : S.R p f = S.R q f) : p = q := by
  obtain ⟨g, ⟨a, h1, h2⟩, -⟩ := hf
  exact Cells.faithR h1 h2 hs ht e

lemma Eqv.faithL {x y z : O} {f : x ⟶ y} (hf : S.Eqv f)
    {p q : S.C y z} (hs : S.s p = S.s q) (ht : S.t p = S.t q) (e : S.L f p = S.L f q) : p = q := by
  obtain ⟨g, -, ⟨a, h1, h2⟩⟩ := hf
  exact Cells.faithL h1 h2 hs ht e

lemma Eqv.fullR {x y z : O} {f : y ⟶ z} (hf : S.Eqv f) (p q : x ⟶ y) (r : S.C x z)
    (hs : S.s r = p ≫ f) (ht : S.t r = q ≫ f) : ∃ k : S.C x y, S.s k = p ∧ S.t k = q ∧ S.R k f = r := by
  obtain ⟨g, ⟨a, h1, h2⟩, ⟨b, h3, h4⟩⟩ := hf
  have c1 : S.t (S.L p a) = S.s (S.R r g) := by simp [h2, hs]
  have c2 : S.t (S.R r g) = S.s (S.n (S.L q a)) := by simp [h2, ht]
  have c3 : S.t (S.v (S.L p a) (S.R r g)) = S.s (S.n (S.L q a)) := by rw [S.t_v _ _ c1, c2]
  have ks : S.s (S.v (S.v (S.L p a) (S.R r g)) (S.n (S.L q a))) = p := by
    rw [S.s_v _ _ c3, S.s_v _ _ c1]; simp [h1]
  have kt : S.t (S.v (S.v (S.L p a) (S.R r g)) (S.n (S.L q a))) = q := by
    rw [S.t_v _ _ c3]; simp [h1]
  refine ⟨_, ks, kt, ?_⟩
  generalize hk : S.v (S.v (S.L p a) (S.R r g)) (S.n (S.L q a)) = k at ks kt
  apply Cells.faithR h3 h4 (by simp [ks, hs]) (by simp [kt, ht])
  have hi := S.inter k a
  rw [h1, h2, S.R_id, ks, kt] at hi
  rw [← S.R_comp]
  refine S.cancel_left (a := S.L p a) (by simp [h2, ks]) c1 ?_
  rw [← hi, ← hk, S.v_assoc _ _ _ c3 (by simp), S.n_v]
  have : S.t (S.L q a) = S.t (S.v (S.L p a) (S.R r g)) := by rw [c3]; simp
  rw [this, S.v_i]

lemma Eqv.fullL {x y z : O} {f : x ⟶ y} (hf : S.Eqv f) (p q : y ⟶ z) (r : S.C x z)
    (hs : S.s r = f ≫ p) (ht : S.t r = f ≫ q) : ∃ k : S.C y z, S.s k = p ∧ S.t k = q ∧ S.L f k = r := by
  obtain ⟨g, ⟨b, h3, h4⟩, ⟨a, h1, h2⟩⟩ := hf
  have c1 : S.t (S.R a p) = S.s (S.L g r) := by simp [h2, hs]
  have c2 : S.t (S.L g r) = S.s (S.n (S.R a q)) := by simp [h2, ht]
  have c3 : S.t (S.v (S.R a p) (S.L g r)) = S.s (S.n (S.R a q)) := by rw [S.t_v _ _ c1, c2]
  have ks : S.s (S.v (S.v (S.R a p) (S.L g r)) (S.n (S.R a q))) = p := by
    rw [S.s_v _ _ c3, S.s_v _ _ c1]; simp [h1]
  have kt : S.t (S.v (S.v (S.R a p) (S.L g r)) (S.n (S.R a q))) = q := by
    rw [S.t_v _ _ c3]; simp [h1]
  refine ⟨_, ks, kt, ?_⟩
  generalize hk : S.v (S.v (S.R a p) (S.L g r)) (S.n (S.R a q)) = k at ks kt
  apply Cells.faithL h3 h4 (by simp [ks, hs]) (by simp [kt, ht])
  have hi := S.inter a k
  rw [h1, h2, S.L_id, ks, kt] at hi
  rw [← S.L_comp]
  refine S.cancel_left (a := S.R a p) (by simp [h2, ks]) c1 ?_
  rw [hi, ← hk, S.v_assoc _ _ _ c3 (by simp), S.n_v]
  have : S.t (S.R a q) = S.t (S.v (S.R a p) (S.L g r)) := by rw [c3]; simp
  rw [this, S.v_i]

end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX
universe u v w
namespace Cells
variable {O : Type u} [Category.{v} O] (S : Cells.{u,v,w} O)

/-- stable thin wide subgroupoids -/
structure Cong (b : O) where
  r : ∀ {x : O}, S.C x b → Prop
  is : ∀ {x : O} {a : S.C x b}, S.Is a → r a
  v : ∀ {x : O} {a a' : S.C x b}, S.t a = S.s a' → r a → r a' → r (S.v a a')
  n : ∀ {x : O} {a : S.C x b}, r a → r (S.n a)
  L : ∀ {x y : O} (d : y ⟶ x) {a : S.C x b}, r a → r (S.L d a)
  thin : ∀ {x : O} {a : S.C x b}, r a → S.t a = S.s a → S.Is a

def FL (b : O) : Prop := ∀ K : S.Cong b, ∃ c : b ⟶ b, (∃ a : S.C b b, S.s a = 𝟙 b ∧ S.t a = c) ∧
  ∀ (x : O) (k : S.C x b), K.r k → S.Is (S.R k c)

variable {S}

def kerCong {b : O} (m : b ⟶ b) (hm : S.Eqv m) : S.Cong b where
  r a := S.Is (S.R a m)
  is h := h.R m
  v e h h' := by rw [S.R_v _ _ _ e]; exact h.v h' (by simp [e])
  n h := by rw [S.R_n]; exact h.n
  L d a h := by rw [← S.L_R]; exact h.L d
  thin {x a} h e := by
    refine hm.faithR (by simp) (by simp [e]) ?_
    unfold Is at h; rw [h]; simp

lemma exists_max (b : O) : ∃ K : S.Cong b, ∀ K' : S.Cong b,
    (∀ (x : O) (a : S.C x b), K.r a → K'.r a) → ∀ (x : O) (a : S.C x b), K'.r a → K.r a := by
  have : Std.Refl (fun K K' : S.Cong b => ∀ (x : O) (a : S.C x b), K.r a → K'.r a) := ⟨fun K x a h => h⟩
  refine exists_maximal_of_chains_bounded
    (r := fun K K' : S.Cong b => ∀ (x : O) (a : S.C x b), K.r a → K'.r a) ?_ (fun h h' x a ha => h' x a (h x a ha))
  intro c hc
  refine ⟨⟨fun a => S.Is a ∨ ∃ K ∈ c, K.r a, fun h => Or.inl h, ?_, ?_, ?_, ?_⟩, fun K hK x a ha => Or.inr ⟨K, hK, ha⟩⟩
  · rintro x a a' e (h | ⟨K, hK, h⟩) (h' | ⟨K', hK', h'⟩)
    · exact Or.inl (h.v h' e)
    · exact Or.inr ⟨K', hK', K'.v e (K'.is h) h'⟩
    · exact Or.inr ⟨K, hK, K.v e h (K.is h')⟩
    · rcases hc.total hK hK' with l | l
      · exact Or.inr ⟨K', hK', K'.v e (l _ _ h) h'⟩
      · exact Or.inr ⟨K, hK, K.v e h (l _ _ h')⟩
  · rintro x a (h | ⟨K, hK, h⟩)
    · exact Or.inl h.n
    · exact Or.inr ⟨K, hK, K.n h⟩
  · rintro x y d a (h | ⟨K, hK, h⟩)
    · exact Or.inl (h.L d)
    · exact Or.inr ⟨K, hK, K.L d h⟩
  · rintro x a (h | ⟨K, hK, h⟩) e
    · exact h
    · exact K.thin h e

lemma step1 {b : O} (hE : ∀ {x y : O} (f : x ⟶ y), S.Eqv f) (h : S.FL b) :
    ∃ c : b ⟶ b, (∃ a : S.C b b, S.s a = 𝟙 b ∧ S.t a = c) ∧
      ∀ (m : b ⟶ b) {x : O} (f f' : x ⟶ b) (a : S.C x b), S.s a = f ≫ c → S.t a = f' ≫ c →
        S.Is (S.R a m) → S.Is a := by
  obtain ⟨K, hK⟩ := S.exists_max b
  obtain ⟨c, h1, h2⟩ := h K
  refine ⟨c, h1, ?_⟩
  intro m x f f' a hs ht ha
  obtain ⟨k, k1, k2, rfl⟩ := (hE c).fullR f f' a hs ht
  apply h2
  refine hK (kerCong (c ≫ m) (hE _)) ?_ x k ?_
  · intro y a' ha'
    change S.Is (S.R a' (c ≫ m))
    rw [S.R_comp]; exact (h2 _ _ ha').R m
  · change S.Is (S.R k (c ≫ m))
    rw [S.R_comp]; exact ha

lemma canc {b c : O} {m : b ⟶ c} (hm : S.Eqv m) {x : O} {p q : x ⟶ b}
    (star : ∀ (a : S.C x b), S.s a = p → S.t a = q → S.Is (S.R a m) → S.Is a)
    (e : p ≫ m = q ≫ m) : p = q := by
  obtain ⟨k, k1, k2, k3⟩ := hm.fullR p q (S.i (p ≫ m)) (by simp) (by simp [e])
  have := (star k k1 k2 (by rw [k3]; exact is_i _ _)).st
  rw [← k1, ← k2, this]

/-- powers -/
def pE {b : O} (E : b ⟶ b) : ℕ → (b ⟶ b)
  | 0 => 𝟙 b
  | n+1 => pE E n ≫ E

variable (S) in
def pB {b : O} (E : b ⟶ b) (B : S.C b b) : ℕ → S.C b b
  | 0 => S.i (𝟙 b)
  | n+1 => S.v (pB E B n) (S.L (pE E n) B)

lemma pE_add {b : O} (E : b ⟶ b) (m n : ℕ) : pE E (m + n) = pE E m ≫ pE E n := by
  induction n with
  | zero => simp [pE]
  | succ n ih => rw [← add_assoc]; simp [pE, ih]

lemma pB_st {b : O} {E : b ⟶ b} {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E) (n : ℕ) :
    S.s (S.pB E B n) = 𝟙 b ∧ S.t (S.pB E B n) = pE E n := by
  induction n with
  | zero => simp [pE, pB]
  | succ n ih =>
    have : S.t (S.pB E B n) = S.s (S.L (pE E n) B) := by simp [ih.2, h1]
    simp only [pB]
    rw [S.s_v _ _ this, S.t_v _ _ this]; simp [ih.1, h2, pE]

lemma pB_add {b : O} {E : b ⟶ b} {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E) (m n : ℕ) :
    S.pB E B (m + n) = S.v (S.pB E B m) (S.L (pE E m) (S.pB E B n)) := by
  induction n with
  | zero =>
    have := (pB_st h1 h2 m).2
    simp only [add_zero, pB, L_i, Category.comp_id]; rw [← this, S.v_i]
  | succ n ih =>
    have a1 := (pB_st h1 h2 m).2
    have a2 := (pB_st h1 h2 n).2
    have a3 := (pB_st h1 h2 n).1
    rw [← add_assoc]; simp only [pB]
    rw [ih, S.L_v _ _ _ (by simp [a2, h1]), pE_add, S.L_comp, S.v_assoc _ _ _ (by simp [a1, a3]) (by simp [a2, h1])]

variable (S) in
/-- the cell w -> w E^k -/
def P {b x : O} (E : b ⟶ b) (B : S.C b b) (w : x ⟶ b) (k : ℕ) : S.C x b := S.L w (S.pB E B k)

section
variable {b x : O} {E : b ⟶ b} {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E) (w : x ⟶ b)
include h1 h2
lemma P_s (k : ℕ) : S.s (S.P E B w k) = w := by simp [P, (pB_st h1 h2 k).1]
lemma P_t (k : ℕ) : S.t (S.P E B w k) = w ≫ pE E k := by simp [P, (pB_st h1 h2 k).2]
lemma P_add (k l : ℕ) : S.P E B w (k + l) = S.v (S.P E B w k) (S.P E B (w ≫ pE E k) l) := by
  rw [P, pB_add h1 h2, S.L_v _ _ _ (by simp [(pB_st h1 h2 k).2, (pB_st h1 h2 l).1]), P, P, S.L_comp]
omit h1 h2 in
lemma P_zero : S.P E B w 0 = S.i w := by simp [P, pB]
omit h1 h2 in
lemma P_L {y : O} (d : y ⟶ x) (k : ℕ) : S.L d (S.P E B w k) = S.P E B (d ≫ w) k := by
  rw [P, P, S.L_comp]
/-- cocycle form -/
lemma P_quot (k l m : ℕ) : S.v (S.n (S.P E B w (m + k))) (S.P E B w (m + l)) =
    S.v (S.n (S.P E B (w ≫ pE E m) k)) (S.P E B (w ≫ pE E m) l) := by
  have s := fun j (w : x ⟶ b) => P_s h1 h2 w j
  have t := fun j (w : x ⟶ b) => P_t h1 h2 w j
  have c1 : S.t (S.P E B w (m+k)) = S.s (S.v (S.n (S.P E B (w ≫ pE E m) k)) (S.P E B (w ≫ pE E m) l)) := by
    rw [S.s_v _ _ (by simp [s])]; simp [t, pE_add]
  refine S.cancel_left (a := S.P E B w (m + k)) (by rw [S.s_v _ _ (by simp [s])]; simp) c1 ?_
  rw [← S.v_assoc _ _ _ (by simp) (by simp [s]), S.v_n, s]
  have e1 : S.v (S.i w) (S.P E B w (m + l)) = S.P E B w (m+l) := by
    have := S.i_v (S.P E B w (m + l)); rwa [s] at this
  rw [e1, P_add h1 h2, P_add h1 h2, S.v_assoc (S.P E B w m) _ _ (by simp [s, t]) (by rw [S.s_v _ _ (by simp [s])]; simp),
    ← S.v_assoc (S.P E B (w ≫ pE E m) k) _ _ (by simp) (by simp [s]), S.v_n, s]
  have e2 := S.i_v (S.P E B (w ≫ pE E m) l)
  rw [s] at e2
  rw [e2]
end

end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX
universe u v w
namespace Cells
variable {O : Type u} [Category.{v} O] {S : Cells.{u,v,w} O}

variable (S) in
def Q {b x : O} (E : b ⟶ b) (B : S.C b b) (w : x ⟶ b) (k l : ℕ) : S.C x b :=
  S.v (S.n (S.P E B w k)) (S.P E B w l)

section
variable {b x : O} {E : b ⟶ b} {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E) (w : x ⟶ b)
include h1 h2
lemma Q_s (k l : ℕ) : S.s (S.Q E B w k l) = w ≫ pE E k := by
  rw [Q, S.s_v _ _ (by simp [P_s h1 h2])]; simp [P_t h1 h2]
lemma Q_t (k l : ℕ) : S.t (S.Q E B w k l) = w ≫ pE E l := by
  rw [Q, S.t_v _ _ (by simp [P_s h1 h2])]; simp [P_t h1 h2]
lemma Q_n (k l : ℕ) : S.n (S.Q E B w k l) = S.Q E B w l k := by
  symm
  apply S.eq_n (by simp [Q_s h1 h2, Q_t h1 h2])
  rw [Q_s h1 h2, Q, Q, S.v_assoc _ _ _ (by simp [P_s h1 h2]) (by rw [S.s_v _ _ (by simp [P_s h1 h2])]; simp),
    ← S.v_assoc (S.P E B w l) _ _ (by simp) (by simp [P_s h1 h2]), S.v_n, P_s h1 h2]
  have := S.i_v (S.P E B w k)
  rw [P_s h1 h2] at this
  rw [this, S.n_v, P_t h1 h2]
lemma Q_v (k l j : ℕ) : S.v (S.Q E B w k l) (S.Q E B w l j) = S.Q E B w k j := by
  rw [Q, Q, S.v_assoc _ _ _ (by simp [P_s h1 h2]) (by rw [S.s_v _ _ (by simp [P_s h1 h2])]; simp),
    ← S.v_assoc (S.P E B w l) _ _ (by simp) (by simp [P_s h1 h2]), S.v_n, P_s h1 h2]
  have := S.i_v (S.P E B w j)
  rw [P_s h1 h2] at this
  rw [this, Q]
end

lemma step2 {b : O} {c : b ⟶ b} (hE : ∀ {x y : O} (f : x ⟶ y), S.Eqv f) (fl : S.FL b)
    (star : ∀ (m : b ⟶ b) {x : O} (f f' : x ⟶ b) (a : S.C x b), S.s a = f ≫ c → S.t a = f' ≫ c →
        S.Is (S.R a m) → S.Is a)
    {E E' : b ⟶ b} (hEE : E = E' ≫ c) {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E)
    {x0 : O} (f0 : x0 ⟶ b)
    (H : ∀ (y : O) (d : y ⟶ x0) (l m : ℕ), (d ≫ (f0 ≫ c) ≫ pE E l) ≫ pE E m = d ≫ (f0 ≫ c) ≫ pE E l →
      S.Is (S.P E B (d ≫ (f0 ≫ c) ≫ pE E l) m)) : S.Is (S.L (f0 ≫ c) B) := by
  have hpc : ∀ l, ∃ e : b ⟶ b, c ≫ pE E l = e ≫ c := by
    intro l
    cases l with
    | zero => exact ⟨𝟙 b, by simp [pE]⟩
    | succ l => exact ⟨c ≫ pE E l ≫ E', by simp [pE, hEE]⟩
  let U : ∀ y : O, (y ⟶ b) → Prop := fun y v => ∃ (d : y ⟶ x0) (l : ℕ), v = d ≫ (f0 ≫ c) ≫ pE E l
  have hUE : ∀ {y : O} {v : y ⟶ b} (m : ℕ), U y v → U y (v ≫ pE E m) := by
    rintro y v m ⟨d, l, rfl⟩
    exact ⟨d, l + m, by simp [pE_add]⟩
  have hUc : ∀ {y : O} {v : y ⟶ b}, U y v → ∃ f : y ⟶ b, v = f ≫ c := by
    rintro y v ⟨d, l, rfl⟩
    obtain ⟨e, he⟩ := hpc l
    exact ⟨d ≫ f0 ≫ e, by simp [he]⟩
  have hcan : ∀ {y : O} {v v' : y ⟶ b}, U y v → U y v' → ∀ k, v ≫ pE E k = v' ≫ pE E k → v = v' := by
    intro y v v' hv hv' k e
    obtain ⟨f, rfl⟩ := hUc hv
    obtain ⟨f', rfl⟩ := hUc hv'
    exact canc (hE (pE E k)) (fun a => star (pE E k) f f' a) e
  have H' : ∀ {y : O} {v : y ⟶ b}, U y v → ∀ m, v ≫ pE E m = v → S.Is (S.P E B v m) := by
    rintro y v ⟨d, l, rfl⟩ m e
    exact H y d l m e
  let K : S.Cong b :=
    { r := fun {x} a => S.Is a ∨ ∃ v, U x v ∧ ∃ k l, a = S.Q E B v k l
      is := fun h => Or.inl h
      v := by
        rintro x a a' e (h | ⟨v, hv, k, l, rfl⟩) (h' | ⟨v', hv', k', l', rfl⟩)
        · exact Or.inl (h.v h' e)
        · rw [h.v_left e]; exact Or.inr ⟨v', hv', k', l', rfl⟩
        · rw [h'.v_right e]; exact Or.inr ⟨v, hv, k, l, rfl⟩
        · right
          rw [Q_t h1 h2, Q_s h1 h2] at e
          rcases le_total k' l with hl | hl
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
            rw [pE_add, ← Category.assoc] at e
            have := hcan (hUE m hv) hv' k' e
            subst this
            refine ⟨v, hv, k, m + l', ?_⟩
            rw [Q, Q, ← P_quot h1 h2]
            exact Q_v h1 h2 v k (m + k') (m + l')
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
            rw [pE_add, ← Category.assoc] at e
            have := hcan hv (hUE m hv') l e
            subst this
            refine ⟨v', hv', m + k, l', ?_⟩
            rw [Q, Q, ← P_quot h1 h2]
            exact Q_v h1 h2 v' (m + k) (m + l) l'
      n := by
        rintro x a (h | ⟨v, hv, k, l, rfl⟩)
        · exact Or.inl h.n
        · exact Or.inr ⟨v, hv, l, k, Q_n h1 h2 _ _ _⟩
      L := by
        rintro x y d a (h | ⟨v, ⟨d', l', rfl⟩, k, l, rfl⟩)
        · exact Or.inl (h.L d)
        · refine Or.inr ⟨d ≫ d' ≫ (f0 ≫ c) ≫ pE E l', ⟨d ≫ d', l', by simp⟩, k, l, ?_⟩
          rw [Q, S.L_v _ _ _ (by simp [P_s h1 h2]), L_n, P_L, P_L, Q]
      thin := by
        rintro x a (h | ⟨v, hv, k, l, rfl⟩) e
        · exact h
        · rw [Q_t h1 h2, Q_s h1 h2] at e
          have key : ∀ m j, v ≫ pE E (m + j) = v ≫ pE E j → S.P E B v (m + j) = S.P E B v j := by
            intro m j e
            rw [pE_add, ← Category.assoc] at e
            have e' := hcan (hUE m hv) hv j e
            rw [P_add h1 h2, (H' hv m e').v_left (by rw [P_t h1 h2, P_s h1 h2]), e']
          have : S.P E B v k = S.P E B v l := by
            rcases le_total k l with hl | hl
            · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
              exact (key m k e).symm
            · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
              exact key m l e.symm
          rw [Q, this, S.n_v]; exact is_i _ _ }
  obtain ⟨c1, -, hc1⟩ := fl K
  have e0 : S.L (f0 ≫ c) B = S.Q E B (f0 ≫ c) 0 1 := by
    have : S.pB E B 1 = B := by
      simp only [pB, pE, S.L_id]; rw [← h1, S.i_v]
    rw [Q, P_zero, n_i, P, this]
    have := S.i_v (S.L (f0 ≫ c) B)
    simp only [s_L, h1, Category.comp_id] at this
    simp [this]
  apply star c1 f0 (f0 ≫ c ≫ E') _ (by simp [h1]) (by simp [h2, hEE])
  rw [e0]
  exact hc1 _ _ (Or.inr ⟨f0 ≫ c, ⟨𝟙 _, 0, by simp [pE]⟩, 0, 1, rfl⟩)

lemma step3 {b : O} {c : b ⟶ b} (hE : ∀ {x y : O} (f : x ⟶ y), S.Eqv f) (fl : S.FL b)
    (star : ∀ (m : b ⟶ b) {x : O} (f f' : x ⟶ b) (a : S.C x b), S.s a = f ≫ c → S.t a = f' ≫ c →
        S.Is (S.R a m) → S.Is a)
    {g : b ⟶ b} {B : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = (g ≫ c) ≫ (g ≫ c))
    (hne : S.L (g ≫ c) B ≠ S.R B (g ≫ c))
    {x0 : O} (f0 : x0 ⟶ b) (j : b ⟶ x0) (H : S.Is (S.L (f0 ≫ c) B)) : False := by
  obtain ⟨s, hs⟩ : ∃ s, s = c ≫ j ≫ f0 ≫ c := ⟨_, rfl⟩
  have Hs : ∀ {x : O} (d : x ⟶ b), S.Is (S.L (d ≫ s) B) := by
    intro x d
    have := H.L (d ≫ c ≫ j)
    rw [← S.L_comp] at this
    simpa [hs] using this
  obtain ⟨h, -, b1, b11, b12⟩ := hE (s ≫ g ≫ c)
  obtain ⟨c', ⟨a2, a21, a22⟩, -⟩ := hE c
  obtain ⟨s', hs'⟩ : ∃ s', s' = c ≫ c' ≫ s ≫ h ≫ s ≫ g ≫ c := ⟨_, rfl⟩
  have Hs' : ∀ {x : O} (d : x ⟶ b), ¬ S.Is (S.L (d ≫ s') B) := by
    intro x d hd
    apply hne
    have := Hs (d ≫ c ≫ c' ≫ s ≫ h)
    obtain ⟨m, hm⟩ : ∃ m, m = (d ≫ c ≫ c' ≫ s ≫ h) ≫ s := ⟨_, rfl⟩
    rw [← hm] at this
    have e : d ≫ s' = m ≫ g ≫ c := by simp [hs', hm]
    rw [e, S.L_comp] at hd
    refine (hE m).faithL (by simp [h1]) (by simp [h2]) (hd.eq ?_ (by simp [h1]))
    rw [S.L_R]; exact this.R _
  obtain ⟨ω, w1, w2⟩ : ∃ ω : S.C b b, S.s ω = s ∧ S.t ω = s' := by
    have e : S.t (S.R a2 s) = S.s (S.L (c ≫ c' ≫ s) b1) := by simp [a22, b11]
    refine ⟨S.v (S.R a2 s) (S.L (c ≫ c' ≫ s) b1), ?_, ?_⟩
    · rw [S.s_v _ _ e]; simp [a21]
    · rw [S.t_v _ _ e]; simp [b12, hs']
  have key : ∀ (m m1 : b ⟶ b), (c ≫ m = s ∧ c ≫ m1 = s') ∨ (c ≫ m = s' ∧ c ≫ m1 = s) → ∀ {x : O} (v v' : x ⟶ b),
      v ≫ c ≫ m = v' ≫ c ≫ m → S.L v ω = S.L v' ω := by
    intro m m1 hm x v v' e
    obtain ⟨k, k1, k2, k3⟩ := (hE (c ≫ m)).fullR v v' (S.i (v ≫ c ≫ m)) (by simp) (by simp [e])
    have hk : S.Is (S.R k c) := star m v v' _ (by simp [k1]) (by simp [k2]) (by
      rw [← S.R_comp, k3]; exact is_i _ _)
    have hk1 : S.Is (S.R k s) ∧ S.Is (S.R k s') := by
      rcases hm with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [← r1, ← r2, S.R_comp, S.R_comp] <;> exact ⟨hk.R _, hk.R _⟩
    have := S.inter k ω
    rw [w1, w2, hk1.1.v_left (by simp [w1]), hk1.2.v_right (by simp [w2]), k1, k2] at this
    exact this.symm
  have key1 : ∀ {x : O} (v v' : x ⟶ b), v ≫ s = v' ≫ s → S.L v ω = S.L v' ω := fun v v' e =>
    key (j ≫ f0 ≫ c) (c' ≫ s ≫ h ≫ s ≫ g ≫ c) (Or.inl ⟨hs.symm, hs'.symm⟩) v v' (by rw [← hs]; exact e)
  have key2 : ∀ {x : O} (v v' : x ⟶ b), v ≫ s' = v' ≫ s' → S.L v ω = S.L v' ω := fun v v' e =>
    key (c' ≫ s ≫ h ≫ s ≫ g ≫ c) (j ≫ f0 ≫ c) (Or.inr ⟨hs'.symm, hs.symm⟩) v v' (by rw [← hs']; exact e)
  let K : S.Cong b :=
    { r := fun {x} a => S.Is a ∨ ∃ v : x ⟶ b, a = S.L v ω ∨ a = S.n (S.L v ω)
      is := fun h => Or.inl h
      v := by
        rintro x a a' e (h | ⟨v, hv⟩) (h' | ⟨v', hv'⟩)
        · exact Or.inl (h.v h' e)
        · rw [h.v_left e]; exact Or.inr ⟨v', hv'⟩
        · rw [h'.v_right e]; exact Or.inr ⟨v, hv⟩
        · rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp only [t_L, s_L, t_n, s_n, w1, w2] at e
          · exact absurd (Hs v') (by rw [← e]; exact Hs' v)
          · left; rw [key2 v v' e, S.v_n]; exact is_i _ _
          · left; rw [key1 v v' e, S.n_v]; exact is_i _ _
          · exact absurd (Hs v) (by rw [e]; exact Hs' v')
      n := by
        rintro x a (h | ⟨v, rfl | rfl⟩)
        · exact Or.inl h.n
        · exact Or.inr ⟨v, Or.inr rfl⟩
        · exact Or.inr ⟨v, Or.inl (n_n _ _)⟩
      L := by
        rintro x y d a (h | ⟨v, rfl | rfl⟩)
        · exact Or.inl (h.L d)
        · exact Or.inr ⟨d ≫ v, Or.inl (S.L_comp _ _ _).symm⟩
        · exact Or.inr ⟨d ≫ v, Or.inr (by rw [L_n, S.L_comp])⟩
      thin := by
        rintro x a (h | ⟨v, rfl | rfl⟩) e
        · exact h
        · simp only [t_L, s_L, w1, w2] at e
          exact absurd (Hs v) (by rw [← e]; exact Hs' v)
        · simp only [t_L, s_L, t_n, s_n, w1, w2] at e
          exact absurd (Hs v) (by rw [e]; exact Hs' v) }
  obtain ⟨c2, -, hc2⟩ := fl K
  have h3 : S.Is ω := by
    refine star c2 (c ≫ j ≫ f0) (c ≫ c' ≫ s ≫ h ≫ s ≫ g) ω (by simp [w1, hs]) (by simp [w2, hs']) ?_
    exact hc2 _ _ (Or.inr ⟨𝟙 _, Or.inl (S.L_id _).symm⟩)
  have h4 := h3.st
  rw [w1, w2] at h4
  have := Hs (𝟙 b)
  rw [← h4] at this
  exact Hs' _ this

end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX
universe u v w
namespace Cells
variable {O : Type u} [Category.{v} O] {S : Cells.{u,v,w} O}

variable (S) in
def pw {b : O} (τ : S.C b b) : ℕ → S.C b b
  | 0 => S.i (𝟙 b)
  | n+1 => S.v (pw τ n) τ

lemma pw_st {b : O} {τ : S.C b b} (h1 : S.s τ = 𝟙 b) (h2 : S.t τ = 𝟙 b) (n : ℕ) :
    S.s (S.pw τ n) = 𝟙 b ∧ S.t (S.pw τ n) = 𝟙 b := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    simp only [pw]
    rw [S.s_v _ _ (by rw [ih.2, h1]), S.t_v _ _ (by rw [ih.2, h1])]; exact ⟨ih.1, h2⟩

lemma pB_tw {b : O} {E : b ⟶ b} {B τ : S.C b b} (h1 : S.s B = 𝟙 b) (h2 : S.t B = E)
    (h3 : S.s τ = 𝟙 b) (h4 : S.t τ = 𝟙 b) (n : ℕ) :
    S.pB E (S.v τ B) n = S.v (S.pw τ n) (S.pB E B n) := by
  induction n with
  | zero => simp only [pB, pw]; have := S.i_v (S.i (𝟙 b)); simpa using this.symm
  | succ n ih =>
    have p1 := pB_st h1 h2 n
    have p2 := pw_st h3 h4 n
    simp only [pB, pw]
    have hi := S.inter (S.pB E B n) τ
    rw [p1.1, p1.2, h3, h4, S.R_id, S.L_id] at hi
    rw [ih, S.L_v _ _ _ (by rw [h4, h1]), S.v_assoc _ _ _ (by rw [p2.2, p1.1]) (by rw [S.s_v _ _ (by simp [h1, h4])]; simp [p1, h3]),
      ← S.v_assoc (S.pB E B n) _ _ (by simp [p1, h3]) (by simp [h4, h1]), hi,
      S.v_assoc _ _ _ (by rw [p1.1, h4]) (by simp [p1, h1]),
      S.v_assoc _ _ _ (by rw [p2.2, h3]) (by rw [S.s_v _ _ (by simp [p1, h1]), p1.1, h4])]

theorem alg {b : O} (hE : ∀ {x y : O} (f : x ⟶ y), S.Eqv f) (hconn : ∀ x y : O, Nonempty (x ⟶ y))
    (fl : S.FL b)
    (hdiv : ∀ a : S.C b b, S.s a = 𝟙 b → S.t a = 𝟙 b → ∀ n ≥ 1, ∃ τ : S.C b b,
      S.s τ = 𝟙 b ∧ S.t τ = 𝟙 b ∧ S.pw τ n = a)
    (hk : ∃ g : b ⟶ b, (∃ B : S.C b b, S.s B = 𝟙 b ∧ S.t B = g ≫ g) ∧
      ∀ B : S.C b b, S.s B = 𝟙 b → S.t B = g ≫ g → S.L g B ≠ S.R B g) : False := by
  obtain ⟨g, ⟨B0, b1, b2⟩, hg⟩ := hk
  obtain ⟨c, ⟨a, a1, a2⟩, star⟩ := step1 hE fl
  have hG : (∃ B : S.C b b, S.s B = 𝟙 b ∧ S.t B = (g ≫ c) ≫ (g ≫ c)) ∧
      ∀ B : S.C b b, S.s B = 𝟙 b → S.t B = (g ≫ c) ≫ (g ≫ c) → S.L (g ≫ c) B ≠ S.R B (g ≫ c) := by
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = S.L g a := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = g ≫ c := ⟨_, rfl⟩
    have t1 : S.s θ = g := by simp [hθ, a1]
    have t2 : S.t θ = G := by simp [hθ, a2, hG]
    rw [← hG]
    obtain ⟨T, hT⟩ : ∃ T, T = S.v (S.R θ g) (S.L G θ) := ⟨_, rfl⟩
    have cT : S.t (S.R θ g) = S.s (S.L G θ) := by simp [t1, t2]
    have T1 : S.s T = g ≫ g := by rw [hT, S.s_v _ _ cT]; simp [t1]
    have T2 : S.t T = G ≫ G := by rw [hT, S.t_v _ _ cT]; simp [t2]
    refine ⟨⟨S.v B0 T, by rw [S.s_v _ _ (by rw [b2, T1]), b1], by rw [S.t_v _ _ (by rw [b2, T1]), T2]⟩, ?_⟩
    intro B' b1' b2' e
    have c0 : S.t B' = S.s (S.n T) := by simp [b2', T2]
    obtain ⟨B, hB⟩ : ∃ B, B = S.v B' (S.n T) := ⟨_, rfl⟩
    have B1 : S.s B = 𝟙 b := by rw [hB, S.s_v _ _ c0, b1']
    have B2 : S.t B = g ≫ g := by rw [hB, S.t_v _ _ c0]; simp [T1]
    have hBT : S.v B T = B' := by
      rw [hB, S.v_assoc _ _ _ c0 (by simp), S.n_v, T2, ← b2', S.v_i]
    apply hg B B1 B2
    -- cancel θ³
    refine S.cancel_right (b := S.v (S.R T g) (S.L (G ≫ G) θ)) ?_ ?_ ?_
    · rw [S.s_v _ _ (by simp [t1, T2])]; simp [B2, T1]
    · rw [S.s_v _ _ (by simp [t1, T2])]; simp [B2, T1]
    · have e1 : S.v (S.R T g) (S.L (G ≫ G) θ) = S.v (S.R θ (g ≫ g)) (S.L G T) := by
        rw [hT, S.R_v _ _ _ cT, S.L_v _ _ _ cT, S.L_R, ← S.R_comp, ← S.L_comp,
          S.v_assoc _ _ _ (by simp [t1, t2]) (by simp [t1, t2])]
      have e2 : S.v (S.L g B) (S.v (S.R θ (g ≫ g)) (S.L G T)) = S.v θ (S.L G B') := by
        have := S.inter θ B
        rw [t1, t2, B1, B2, S.R_id] at this
        rw [← S.v_assoc _ _ _ (by simp [t1, B2]) (by simp [t2, T1]), ← this,
          S.v_assoc _ _ _ (by simp [t2, B1]) (by simp [B2, T1]), ← S.L_v _ _ _ (by rw [B2, T1]), hBT]
      have e3 : S.v (S.R B g) (S.v (S.R T g) (S.L (G ≫ G) θ)) = S.v θ (S.R B' G) := by
        have := S.inter B' θ
        rw [t1, t2, b1', b2', S.L_id] at this
        rw [← S.v_assoc _ _ _ (by simp [T1, B2]) (by simp [t1, T2]), ← S.R_v _ _ _ (by rw [B2, T1]), hBT, this]
      rw [e3, e1, e2, e]
  clear hg b1 b2 B0
  obtain ⟨⟨B, h1, h2⟩, hG⟩ := hG
  have hEE : (g ≫ c) ≫ (g ≫ c) = ((g ≫ c) ≫ g) ≫ c := by simp
  by_cases hA : ∃ n, 1 ≤ n ∧ ∃ (x : O) (f : x ⟶ b), (f ≫ c) ≫ pE ((g ≫ c) ≫ (g ≫ c)) n = f ≫ c
  · classical
    obtain ⟨n, ⟨hn, x0, f0, hf⟩, hmin⟩ : ∃ n, (1 ≤ n ∧ ∃ (x : O) (f : x ⟶ b),
        (f ≫ c) ≫ pE ((g ≫ c) ≫ (g ≫ c)) n = f ≫ c) ∧ ∀ k, 1 ≤ k → k < n → ∀ (x : O) (f : x ⟶ b),
        (f ≫ c) ≫ pE ((g ≫ c) ≫ (g ≫ c)) k ≠ f ≫ c := by
      refine ⟨Nat.find hA, Nat.find_spec hA, ?_⟩
      intro k hk hkn x f e
      exact Nat.find_min hA hkn ⟨hk, x, f, e⟩
    obtain ⟨E, hE0⟩ : ∃ E, E = (g ≫ c) ≫ (g ≫ c) := ⟨_, rfl⟩
    rw [← hE0] at h2 hf hmin hEE
    obtain ⟨h, h3, h4, h5⟩ := (hE (f0 ≫ c)).fullL (𝟙 b) (𝟙 b) (S.P E B (f0 ≫ c) n)
      (by rw [P_s h1 h2]; simp) (by rw [P_t h1 h2, hf]; simp)
    obtain ⟨τ, t1, t2, t3⟩ := hdiv (S.n h) (by simp [h4]) (by simp [h3]) n hn
    have h1' : S.s (S.v τ B) = 𝟙 b := by rw [S.s_v _ _ (by rw [t2, h1]), t1]
    have h2' : S.t (S.v τ B) = E := by rw [S.t_v _ _ (by rw [t2, h1]), h2]
    have hol : S.Is (S.P E (S.v τ B) (f0 ≫ c) n) := by
      rw [P, pB_tw h1 h2 t1 t2, t3, S.L_v _ _ _ (by simp [h3, pB_st h1 h2 n])]
      change S.Is (S.v _ (S.P E B (f0 ≫ c) n))
      rw [← h5, L_n, S.n_v]; exact is_i _ _
    have hol2 : ∀ (y : O) (d : y ⟶ x0) (l : ℕ),
        (d ≫ (f0 ≫ c) ≫ pE E l) ≫ pE E n = d ≫ (f0 ≫ c) ≫ pE E l ∧
        S.Is (S.P E (S.v τ B) (d ≫ (f0 ≫ c) ≫ pE E l) n) := by
      intro y d l
      have q1 := hol.L d
      rw [P_L] at q1
      have q0 : (d ≫ (f0 ≫ c)) ≫ pE E n = d ≫ f0 ≫ c := by rw [Category.assoc, hf]
      have q2 := P_add h1' h2' (d ≫ f0 ≫ c) l n
      have q3 := P_add h1' h2' (d ≫ f0 ≫ c) n l
      rw [q1.v_left (by rw [P_t h1' h2', P_s h1' h2']), q0, add_comm n l, q2] at q3
      have q4 : S.P E (S.v τ B) ((d ≫ f0 ≫ c) ≫ pE E l) n = S.i ((d ≫ f0 ≫ c) ≫ pE E l) := by
        refine S.cancel_left (a := S.P E (S.v τ B) (d ≫ f0 ≫ c) l) (by rw [P_t h1' h2', P_s h1' h2'])
          (by rw [P_t h1' h2']; simp) ?_
        rw [q3]
        have := S.v_i (S.P E (S.v τ B) (d ≫ f0 ≫ c) l)
        rw [P_t h1' h2'] at this
        exact this.symm
      have q5 : (d ≫ (f0 ≫ c) ≫ pE E l) = (d ≫ f0 ≫ c) ≫ pE E l := by simp
      rw [q5]
      refine ⟨?_, by rw [q4]; exact is_i _ _⟩
      have := congrArg S.t q4
      rw [P_t h1' h2'] at this
      simpa using this
    have hpc : ∀ l, ∃ e : b ⟶ b, c ≫ pE E l = e ≫ c := by
      intro l
      cases l with
      | zero => exact ⟨𝟙 b, by simp [pE]⟩
      | succ l => exact ⟨c ≫ pE E l ≫ ((g ≫ c) ≫ g), by simp [pE, hEE]⟩
    have H := step2 hE fl star hEE h1' h2' f0 (by
      intro y d l m e
      obtain ⟨hv1, hv2⟩ := hol2 y d l
      obtain ⟨f, hf⟩ : ∃ f : y ⟶ b, d ≫ (f0 ≫ c) ≫ pE E l = f ≫ c := by
        obtain ⟨e, he⟩ := hpc l
        exact ⟨d ≫ f0 ≫ e, by simp [he]⟩
      rw [hf] at e hv1 hv2 ⊢
      have mul : ∀ q, (f ≫ c) ≫ pE E (n * q) = f ≫ c ∧ S.Is (S.P E (S.v τ B) (f ≫ c) (n * q)) := by
        intro q
        induction q with
        | zero => exact ⟨by simp [pE], by rw [Nat.mul_zero, P_zero]; exact is_i _ _⟩
        | succ q ih =>
          rw [Nat.mul_succ]
          refine ⟨by rw [pE_add, ← Category.assoc, ih.1, hv1], ?_⟩
          rw [P_add h1' h2', ih.2.v_left (by rw [P_t h1' h2', P_s h1' h2']), ih.1]; exact hv2
      have hm := Nat.div_add_mod m n
      have hr : m % n = 0 := by
        by_contra hr
        refine hmin (m % n) (Nat.one_le_iff_ne_zero.2 hr) (Nat.mod_lt _ hn) y f ?_
        rw [← hm, pE_add, ← Category.assoc, (mul _).1] at e
        exact e
      rw [hr, add_zero] at hm
      rw [← hm]; exact (mul _).2)
    subst hE0
    obtain ⟨j⟩ := hconn b x0
    exact step3 hE fl star h1' h2' (hG _ h1' h2') f0 j H
  · push Not at hA
    have H := step2 hE fl star hEE h1 h2 (𝟙 b) (by
      intro y d l m e
      have hpc : ∃ e : b ⟶ b, c ≫ pE ((g ≫ c) ≫ (g ≫ c)) l = e ≫ c := by
        cases l with
        | zero => exact ⟨𝟙 b, by simp [pE]⟩
        | succ l => exact ⟨c ≫ pE ((g ≫ c) ≫ (g ≫ c)) l ≫ ((g ≫ c) ≫ g), by simp [pE]⟩
      obtain ⟨e', he'⟩ := hpc
      have hf : d ≫ (𝟙 b ≫ c) ≫ pE ((g ≫ c) ≫ (g ≫ c)) l = (d ≫ e') ≫ c := by
        rw [Category.id_comp, he', Category.assoc]
      rw [hf] at e ⊢
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [P_zero]; exact is_i _ _
      · exact absurd e (hA m hm y _))
    exact step3 hE fl star h1 h2 (hG _ h1 h2) (𝟙 b) (𝟙 b) H

end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX
universe u v w
namespace Cells
section
variable {O : Type u} [Category.{v} O] (S : Cells.{u,v,w} O)

/-- isomorphism classes of 1-cells -/
def hoR (x y : O) : Setoid (x ⟶ y) where
  r f g := ∃ a : S.C x y, S.s a = f ∧ S.t a = g
  iseqv := ⟨fun f => ⟨S.i f, by simp, by simp⟩, fun ⟨a, h, h'⟩ => ⟨S.n a, by simp [h'], by simp [h]⟩,
    fun ⟨a, h, h'⟩ ⟨b, k, k'⟩ => ⟨S.v a b, by rw [S.s_v _ _ (by rw [h', k]), h], by rw [S.t_v _ _ (by rw [h', k]), k']⟩⟩

structure Ho (S : Cells.{u,v,w} O) where
  o : O
instance : Category (Ho S) where
  Hom x y := Quotient (S.hoR x.o y.o)
  id x := Quotient.mk _ (𝟙 x.o)
  comp f g := Quotient.map₂ (fun f g => f ≫ g) (by
    rintro f f' ⟨a, rfl, rfl⟩ g g' ⟨b, rfl, rfl⟩
    exact ⟨S.v (S.R a (S.s b)) (S.L (S.t a) b), by rw [S.s_v _ _ (by simp)]; simp, by rw [S.t_v _ _ (by simp)]; simp⟩) f g
  id_comp := by rintro _ _ ⟨f⟩; exact congrArg (Quotient.mk _) (Category.id_comp f)
  comp_id := by rintro _ _ ⟨f⟩; exact congrArg (Quotient.mk _) (Category.comp_id f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact congrArg (Quotient.mk _) (Category.assoc f g h)

/-- the class of a 1-cell -/
def ho {x y : O} (f : x ⟶ y) : (⟨x⟩ : Ho S) ⟶ ⟨y⟩ := Quotient.mk _ f
lemma ho_comp {x y z : O} (f : x ⟶ y) (g : y ⟶ z) : S.ho (f ≫ g) = S.ho f ≫ S.ho g := rfl
lemma ho_id (x : O) : S.ho (𝟙 x) = 𝟙 _ := rfl
variable {S}
lemma ho_eq {x y : O} {f g : x ⟶ y} : S.ho f = S.ho g ↔ ∃ a : S.C x y, S.s a = f ∧ S.t a = g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
lemma eqv_iff {x y : O} (f : x ⟶ y) : S.Eqv f ↔ IsIso (S.ho f) := by
  constructor
  · rintro ⟨g, h1, h2⟩
    exact ⟨S.ho g, (ho_eq.2 h1).symm, (ho_eq.2 h2).symm⟩
  · rintro ⟨g, h1, h2⟩
    induction g using Quotient.ind with
    | _ g => exact ⟨g, ho_eq.1 h1.symm, ho_eq.1 h2.symm⟩
lemma Eqv.inv {x y : O} {f : x ⟶ y} (hf : S.Eqv f) : ∃ g : y ⟶ x, S.Eqv g ∧ (∃ a : S.C x x, S.s a = 𝟙 x ∧ S.t a = f ≫ g) ∧ ∃ b : S.C y y, S.s b = 𝟙 y ∧ S.t b = g ≫ f := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, ⟨f, h2, h1⟩, h1, h2⟩

variable (S) in
/-- the invariant of a loop -/
def HK {b : O} (g : b ⟶ b) : Prop := (∃ B : S.C b b, S.s B = 𝟙 b ∧ S.t B = g ≫ g) ∧
  ∀ B : S.C b b, S.s B = 𝟙 b → S.t B = g ≫ g → S.L g B ≠ S.R B g

lemma hkT {x y : O} {j : x ⟶ y} (hj : S.Eqv j) {g : x ⟶ x} {g' : y ⟶ y} (γ : S.C x y) (hs : S.s γ = g ≫ j) (ht : S.t γ = j ≫ g')
    (h : S.HK g) : S.HK g' := by
  obtain ⟨⟨B0, b1, b2⟩, h⟩ := h
  constructor
  · have c1 : S.t (S.R B0 j) = S.s (S.L g γ) := by simp [b2, hs]
    have c2 : S.t (S.L g γ) = S.s (S.R γ g') := by simp [ht, hs]
    have c3 : S.t (S.v (S.R B0 j) (S.L g γ)) = S.s (S.R γ g') := by rw [S.t_v _ _ c1, c2]
    obtain ⟨k, k1, k2, -⟩ := hj.fullL (𝟙 y) (g' ≫ g') (S.v (S.v (S.R B0 j) (S.L g γ)) (S.R γ g'))
      (by rw [S.s_v _ _ c3, S.s_v _ _ c1]; simp [b1]) (by rw [S.t_v _ _ c3]; simp [ht])
    exact ⟨k, k1, k2⟩
  · intro B' b1' b2' e
    have h0 : S.t (S.L g γ) = S.s (S.R γ g') := by simp [hs, ht]
    obtain ⟨ε, hε⟩ : ∃ ε, ε = S.v (S.L g γ) (S.R γ g') := ⟨_, rfl⟩
    have ε1 : S.s ε = g ≫ g ≫ j := by rw [hε, S.s_v _ _ h0]; simp [hs]
    have ε2 : S.t ε = j ≫ g' ≫ g' := by rw [hε, S.t_v _ _ h0]; simp [ht]
    have c3 : S.t (S.L j B') = S.s (S.n ε) := by simp [ε2, b2']
    obtain ⟨B, k1, k2, k3⟩ := hj.fullR (𝟙 x) (g ≫ g) (S.v (S.L j B') (S.n ε))
      (by rw [S.s_v _ _ c3]; simp [b1']) (by rw [S.t_v _ _ c3]; simp [ε1])
    have k : S.v (S.R B j) ε = S.L j B' := by
      rw [k3, S.v_assoc _ _ _ c3 (by simp), S.n_v, ε2]
      have : S.i (j ≫ g' ≫ g') = S.i (S.t (S.L j B')) := by simp [b2']
      rw [this, S.v_i]
    refine h B k1 k2 ?_
    refine hj.faithR (by simp [k1]) (by simp [k2]) ?_
    rw [← S.L_R, ← S.R_comp]
    have I1 := S.inter B γ
    have I2 := S.inter γ B'
    rw [hs, ht, k1, k2, S.L_id] at I1
    rw [hs, ht, b1', b2', S.R_id] at I2
    have m0 : S.t (S.L g ε) = S.s (S.R γ (g' ≫ g')) := by simp [ε2, hs]
    have m1 : S.t (S.L (g ≫ g) γ) = S.s (S.R ε g') := by simp [ε1, ht]
    have m : S.v (S.L g ε) (S.R γ (g' ≫ g')) = S.v (S.L (g ≫ g) γ) (S.R ε g') := by
      rw [hε, S.L_v _ _ _ h0, S.R_v _ _ _ h0, S.L_comp, S.R_comp, S.L_R, S.v_assoc _ _ _ (by simp [hs, ht]) (by simp [hs, ht])]
    refine S.cancel_right (b := S.v (S.L g ε) (S.R γ (g' ≫ g'))) (by rw [S.s_v _ _ m0]; simp [k2, ε1]) (by rw [S.s_v _ _ m0]; simp [k2, ε1]) ?_
    have e1 : S.v (S.L g (S.R B j)) (S.v (S.L g ε) (S.R γ (g' ≫ g'))) = S.v γ (S.L j (S.L g' B')) := by
      rw [← S.v_assoc _ _ _ (by simp [k2, ε1]) m0, ← S.L_v _ _ _ (by simp [k2, ε1]), k, ← S.L_comp, ← S.L_comp, I2]
    have e2 : S.v (S.R B (g ≫ j)) (S.v (S.L g ε) (S.R γ (g' ≫ g'))) = S.v γ (S.L j (S.L g' B')) := by
      rw [m, ← S.v_assoc _ _ _ (by simp [k2, hs]) m1, I1, S.R_comp, S.v_assoc _ _ _ (by simp [k1, ht]) (by simp [k2, ε1]),
        ← S.R_v _ _ _ (by simp [k2, ε1]), k, ← S.L_R, e]
    rw [e1, e2]

end
end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX
universe u v w u' v' w'
namespace Cells
section
variable {O : Type u} [Category.{v} O] {S : Cells.{u,v,w} O}

lemma eqv_id (x : O) : S.Eqv (𝟙 x) := (eqv_iff _).2 (by rw [ho_id]; infer_instance)
lemma Eqv.congr {x y : O} {f g : x ⟶ y} (hf : S.Eqv f) (a : S.C x y) (h1 : S.s a = f) (h2 : S.t a = g) : S.Eqv g := by
  rw [eqv_iff] at *; rwa [← ho_eq.2 ⟨a, h1, h2⟩]
lemma hk_iso {x : O} {g g' : x ⟶ x} (a : S.C x x) (h1 : S.s a = g) (h2 : S.t a = g') (h : S.HK g) : S.HK g' :=
  hkT (eqv_id x) a (by simp [h1]) (by simp [h2]) h
lemma hk_conj {x y : O} {j : x ⟶ y} (hj : S.Eqv j) {g : x ⟶ x} (h : S.HK g) : ∃ g' : y ⟶ y, S.HK g' := by
  obtain ⟨k, ⟨a, h1, h2⟩, -⟩ := id hj
  exact ⟨k ≫ g ≫ j, hkT hj (S.R a (g ≫ j)) (by simp [h1]) (by simp [h2]) h⟩

variable (S) in
/-- divisibility -/
def DIV (b : O) : Prop := ∀ a : S.C b b, S.s a = 𝟙 b → S.t a = 𝟙 b → ∀ n ≥ 1, ∃ τ : S.C b b,
      S.s τ = 𝟙 b ∧ S.t τ = 𝟙 b ∧ S.pw τ n = a

lemma pw_j {x y : O} (j : x ⟶ y) {τ : S.C y y} {τ' : S.C x x} (h1 : S.s τ = 𝟙 y) (h2 : S.t τ = 𝟙 y) (h1' : S.s τ' = 𝟙 x) (h2' : S.t τ' = 𝟙 x)
    (h : S.L j τ = S.R τ' j) (n : ℕ) : S.L j (S.pw τ n) = S.R (S.pw τ' n) j := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    simp only [pw]
    rw [S.L_v _ _ _ (by rw [(pw_st h1 h2 n).2, h1]), S.R_v _ _ _ (by rw [(pw_st h1' h2' n).2, h1']), ih, h]

lemma div_j {x y : O} {j : x ⟶ y} (hj : S.Eqv j) (h : S.DIV x) : S.DIV y := by
  intro a a1 a2 n hn
  obtain ⟨a', b1, b2, b3⟩ := hj.fullR (𝟙 x) (𝟙 x) (S.L j a) (by simp [a1]) (by simp [a2])
  obtain ⟨τ', c1, c2, c3⟩ := h a' b1 b2 n hn
  obtain ⟨τ, d1, d2, d3⟩ := hj.fullL (𝟙 y) (𝟙 y) (S.R τ' j) (by simp [c1]) (by simp [c2])
  refine ⟨τ, d1, d2, hj.faithL (by rw [(pw_st d1 d2 n).1, a1]) (by rw [(pw_st d1 d2 n).2, a2]) ?_⟩
  rw [pw_j j d1 d2 c1 c2 d3, c3, b3]

variable (S) in
/-- the invariant -/
structure Inv : Prop where
  conn : ∀ x y : O, Nonempty (x ⟶ y)
  eqv : ∀ {x y : O} (f : x ⟶ y), S.Eqv f
  b : ∃ b : O, S.DIV b ∧ ∃ g : b ⟶ b, S.HK g

theorem Inv.false (h : S.Inv) (fl : ∀ b, S.FL b) : False := by
  obtain ⟨b, h1, h2⟩ := h.b
  exact alg h.eqv h.conn (fl b) h1 h2

variable {O' : Type u'} [Category.{v'} O'] {S' : Cells.{u',v',w'} O'}

variable (S S') in
/-- local equivalences -/
structure CF (F : O ⥤ O') where
  c : ∀ {x y : O}, S.C x y → S'.C (F.obj x) (F.obj y)
  c_s : ∀ {x y : O} (a : S.C x y), S'.s (c a) = F.map (S.s a)
  c_t : ∀ {x y : O} (a : S.C x y), S'.t (c a) = F.map (S.t a)
  c_i : ∀ {x y : O} (f : x ⟶ y), c (S.i f) = S'.i (F.map f)
  c_v : ∀ {x y : O} (a b : S.C x y), S.t a = S.s b → c (S.v a b) = S'.v (c a) (c b)
  c_L : ∀ {w x y : O} (f : w ⟶ x) (a : S.C x y), c (S.L f a) = S'.L (F.map f) (c a)
  c_R : ∀ {x y z : O} (a : S.C x y) (g : y ⟶ z), c (S.R a g) = S'.R (c a) (F.map g)
  faith : ∀ {x y : O} {a b : S.C x y}, S.s a = S.s b → S.t a = S.t b → c a = c b → a = b
  full : ∀ {x y : O} (p q : x ⟶ y) (r : S'.C (F.obj x) (F.obj y)), S'.s r = F.map p → S'.t r = F.map q →
    ∃ k : S.C x y, S.s k = p ∧ S.t k = q ∧ c k = r
  ess : ∀ {x y : O} (g : F.obj x ⟶ F.obj y), ∃ (f : x ⟶ y) (a : S'.C (F.obj x) (F.obj y)), S'.s a = F.map f ∧ S'.t a = g

namespace CF
variable {F : O ⥤ O'} (T : CF S S' F)
include T
lemma eqv {x y : O} {f : x ⟶ y} (h : S.Eqv f) : S'.Eqv (F.map f) := by
  obtain ⟨g, ⟨a, a1, a2⟩, ⟨b, b1, b2⟩⟩ := h
  exact ⟨F.map g, ⟨T.c a, by rw [T.c_s, a1, F.map_id], by rw [T.c_t, a2, F.map_comp]⟩,
    ⟨T.c b, by rw [T.c_s, b1, F.map_id], by rw [T.c_t, b2, F.map_comp]⟩⟩
lemma hk {x : O} {g : x ⟶ x} : S.HK g ↔ S'.HK (F.map g) := by
  constructor
  · rintro ⟨⟨B, b1, b2⟩, h⟩
    refine ⟨⟨T.c B, by rw [T.c_s, b1, F.map_id], by rw [T.c_t, b2, F.map_comp]⟩, fun B' b1' b2' e => ?_⟩
    obtain ⟨k, k1, k2, rfl⟩ := T.full (𝟙 x) (g ≫ g) B' (by rw [b1', F.map_id]) (by rw [b2', F.map_comp])
    refine h k k1 k2 (T.faith (by simp [k1]) (by simp [k2]) ?_)
    rw [T.c_L, T.c_R, e]
  · rintro ⟨⟨B, b1, b2⟩, h⟩
    constructor
    · obtain ⟨k, k1, k2, -⟩ := T.full (𝟙 x) (g ≫ g) B (by rw [b1, F.map_id]) (by rw [b2, F.map_comp])
      exact ⟨k, k1, k2⟩
    · intro B' b1' b2' e
      refine h (T.c B') (by rw [T.c_s, b1', F.map_id]) (by rw [T.c_t, b2', F.map_comp]) ?_
      rw [← T.c_L, ← T.c_R, e]
lemma c_pw {x : O} {τ : S.C x x} (h1 : S.s τ = 𝟙 x) (h2 : S.t τ = 𝟙 x) (n : ℕ) : T.c (S.pw τ n) = S'.pw (T.c τ) n := by
  induction n with
  | zero => simp only [pw]; rw [T.c_i, F.map_id]
  | succ n ih => simp only [pw]; rw [T.c_v _ _ (by rw [(pw_st h1 h2 n).2, h1]), ih]
lemma div {x : O} : S.DIV x ↔ S'.DIV (F.obj x) := by
  constructor
  · intro h a a1 a2 n hn
    obtain ⟨k, k1, k2, rfl⟩ := T.full (𝟙 x) (𝟙 x) a (by rw [a1, F.map_id]) (by rw [a2, F.map_id])
    obtain ⟨τ, t1, t2, rfl⟩ := h k k1 k2 n hn
    exact ⟨T.c τ, by rw [T.c_s, t1, F.map_id], by rw [T.c_t, t2, F.map_id], (T.c_pw t1 t2 n).symm⟩
  · intro h a a1 a2 n hn
    obtain ⟨τ, t1, t2, t3⟩ := h (T.c a) (by rw [T.c_s, a1, F.map_id]) (by rw [T.c_t, a2, F.map_id]) n hn
    obtain ⟨k, k1, k2, rfl⟩ := T.full (𝟙 x) (𝟙 x) τ (by rw [t1, F.map_id]) (by rw [t2, F.map_id])
    refine ⟨k, k1, k2, T.faith (by rw [(pw_st k1 k2 n).1, a1]) (by rw [(pw_st k1 k2 n).2, a2]) ?_⟩
    rw [T.c_pw k1 k2, t3]

theorem push (ho : ∀ y : O', ∃ (x : O) (f : F.obj x ⟶ y), S'.Eqv f) (h : S.Inv) : S'.Inv := by
  refine ⟨fun y y' => ?_, fun {y y'} g => ?_, ?_⟩
  · obtain ⟨x, f, k, -⟩ := ho y
    obtain ⟨x', f', -⟩ := ho y'
    obtain ⟨m⟩ := h.conn x x'
    exact ⟨k ≫ F.map m ≫ f'⟩
  · obtain ⟨x, f, hf⟩ := ho y
    obtain ⟨x', f', hf'⟩ := ho y'
    obtain ⟨j, hj, -⟩ := hf'.inv
    obtain ⟨k, a, a1, a2⟩ := T.ess (f ≫ g ≫ j)
    have h1 := (T.eqv (h.eqv k)).congr a a1 a2
    rw [eqv_iff] at *
    rw [ho_comp, ho_comp] at h1
    have h2 := IsIso.of_isIso_comp_left (S'.ho f) (S'.ho g ≫ S'.ho j)
    exact IsIso.of_isIso_comp_right (S'.ho g) (S'.ho j)
  · obtain ⟨b, h1, g, h2⟩ := h.b
    exact ⟨F.obj b, T.div.1 h1, F.map g, T.hk.1 h2⟩

theorem pull (ho : ∀ y : O', ∃ (x : O) (f : F.obj x ⟶ y), S'.Eqv f) (h : S'.Inv) : S.Inv := by
  refine ⟨fun x x' => ?_, fun {x x'} k => ?_, ?_⟩
  · obtain ⟨g⟩ := h.conn (F.obj x) (F.obj x')
    obtain ⟨f, -⟩ := T.ess g
    exact ⟨f⟩
  · obtain ⟨g, ⟨a, a1, a2⟩, ⟨b, b1, b2⟩⟩ := h.eqv (F.map k)
    obtain ⟨g', e, e1, e2⟩ := T.ess g
    have c1 : S'.t a = S'.s (S'.L (F.map k) (S'.n e)) := by simp [a2, e2]
    have c2 : S'.t b = S'.s (S'.R (S'.n e) (F.map k)) := by simp [b2, e2]
    obtain ⟨p, p1, p2, -⟩ := T.full (𝟙 x) (k ≫ g') (S'.v a (S'.L (F.map k) (S'.n e))) (by rw [S'.s_v _ _ c1, a1, F.map_id]) (by rw [S'.t_v _ _ c1]; simp [e1])
    obtain ⟨q, q1, q2, -⟩ := T.full (𝟙 x') (g' ≫ k) (S'.v b (S'.R (S'.n e) (F.map k))) (by rw [S'.s_v _ _ c2, b1, F.map_id]) (by rw [S'.t_v _ _ c2]; simp [e1])
    exact ⟨g', ⟨p, p1, p2⟩, ⟨q, q1, q2⟩⟩
  · obtain ⟨b, h1, g, h2⟩ := h.b
    obtain ⟨x, f, hf⟩ := ho b
    obtain ⟨j, hj, -⟩ := hf.inv
    obtain ⟨g', h3⟩ := hk_conj hj h2
    obtain ⟨m, a, a1, a2⟩ := T.ess g'
    exact ⟨x, T.div.2 (div_j hj h1), m, T.hk.2 (hk_iso (S'.n a) (by simp [a2]) (by simp [a1]) h3)⟩
end CF
end
end Cells
end OMAX
end

section
open CategoryTheory
namespace OMAX

/-- groupoids embedded into groups -/
structure Gd where
  Ob : Type
  G : Type
  [grp : Group G]
  H : Ob → Ob → G → Prop
  one : ∀ x, H x x 1
  mul : ∀ {x y z g h}, H x y g → H y z h → H x z (g * h)
  inv : ∀ {x y g}, H x y g → H y x g⁻¹

instance Gd.instGrp (Γ : Gd) : Group Γ.G := Γ.grp

structure NS (Γ : Gd) (n : ℕ) where
  o : Fin (n+1) → Γ.Ob
  g : Fin (n+1) → Fin (n+1) → Γ.G
  mul : ∀ i j k, g i j * g j k = g i k
  mem : ∀ i j, Γ.H (o i) (o j) (g i j)

lemma NS.ext {Γ : Gd} {n : ℕ} {z z' : NS Γ n} (h : z.o = z'.o) (h' : z.g = z'.g) : z = z' := by
  cases z; cases z'; cases h; cases h'; rfl

namespace NS
variable {Γ : Gd} {n m : ℕ}
lemma g_self (z : NS Γ n) (i) : z.g i i = 1 := by
  have := z.mul i i i; simpa using this
lemma g_inv (z : NS Γ n) (i j) : (z.g i j)⁻¹ = z.g j i := by
  rw [inv_eq_iff_mul_eq_one, z.mul, z.g_self]
def pull (θ : Fin (m+1) → Fin (n+1)) (z : NS Γ n) : NS Γ m where
  o i := z.o (θ i)
  g i j := z.g (θ i) (θ j)
  mul _ _ _ := z.mul _ _ _
  mem _ _ := z.mem _ _
end NS

/-- the nerve -/
def N (Γ : Gd) : SSet.{0} where
  obj n := NS Γ n.unop.len
  map θ := ↾(NS.pull (fun i => θ.unop.toOrderHom i))
  map_id _ := ConcreteCategory.hom_ext _ _ (fun _ => rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun _ => rfl)

lemma N_map {Γ : Gd} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (z : NS Γ n.unop.len) :
    (N Γ).map θ z = NS.pull (fun i => θ.unop.toOrderHom i) z := rfl

/-- constructing simplicial maps -/
def mkHom {X Y : SSet.{0}} (f : ∀ n, X.obj n → Y.obj n)
    (h : ∀ (n m) (θ : n ⟶ m) (x : X.obj n), f m (X.map θ x) = Y.map θ (f n x)) : X ⟶ Y where
  app n := ↾(f n)
  naturality n m θ := by ext x; exact h n m θ x

@[simp] lemma mkHom_app {X Y : SSet.{0}} (f : ∀ n, X.obj n → Y.obj n) (h) (n) (x : X.obj n) :
    (mkHom f h).app n x = f n x := rfl

lemma hom_nat {X Y : SSet.{0}} (f : X ⟶ Y) {n m} (θ : n ⟶ m) (x : X.obj n) :
    f.app m (X.map θ x) = Y.map θ (f.app n x) := by
  have := congrArg (fun k => k x) (f.naturality θ); exact this

lemma comp_app' {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n) (x : X.obj n) :
    (f ≫ g).app n x = g.app n (f.app n x) := rfl

lemma hom_ext' {X Y : SSet.{0}} {f g : X ⟶ Y} (h : ∀ n (x : X.obj n), f.app n x = g.app n x) : f = g := by
  ext n x; exact h n x

/-- cohomologous maps to a nerve -/
def Coh {X : SSet.{0}} {Γ : Gd} (c c' : X ⟶ N Γ) : Prop :=
  ∃ k : X.obj (.op (.mk 0)) → Γ.G,
    (∀ x, Γ.H ((c.app _ x : NS Γ 0).o 0) ((c'.app _ x : NS Γ 0).o 0) (k x)) ∧
    ∀ e : X.obj (.op (.mk 1)),
      (c.app _ e : NS Γ 1).g 0 1 * k (X.map (SimplexCategory.δ 0).op e) =
      k (X.map (SimplexCategory.δ 1).op e) * (c'.app _ e : NS Γ 1).g 0 1

end OMAX
end

section
open CategoryTheory MeasureTheory Set Topology
open scoped ENNReal
namespace OMAX

abbrev UU := Set.Ioc (0:ℝ) 1

/-- step functions -/
structure St (A : Type) where
  f : UU → A

lemma St.ext {A : Type} {q q' : St A} (h : ∀ u, q.f u = q'.f u) : q = q' := by
  cases q; cases q'; congr 1; exact funext h

noncomputable def mu : Measure UU := (volume : Measure ℝ).comap Subtype.val

lemma mu_apply (s : Set UU) : mu s = volume (Subtype.val '' s) :=
  comap_subtype_coe_apply measurableSet_Ioc _ _

instance : IsProbabilityMeasure mu := ⟨by
  rw [mu_apply, Set.image_univ, Subtype.range_coe, Real.volume_Ioc]; simp⟩

noncomputable instance (A : Type) : PseudoEMetricSpace (St A) where
  edist q q' := mu {u | q.f u ≠ q'.f u}
  edist_self q := by simp
  edist_comm q q' := by simp only [ne_comm]
  edist_triangle q q' q'' := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro u hu
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hu (h.1.trans h.2)

lemma St.edist_def {A : Type} (q q' : St A) : edist q q' = mu {u | q.f u ≠ q'.f u} := rfl

/-- postcomposition -/
def St.post {A B : Type} (φ : A → B) (q : St A) : St B := ⟨fun u => φ (q.f u)⟩

lemma St.continuous_post {A B : Type} (φ : A → B) : Continuous (St.post φ) := by
  refine LipschitzWith.continuous (K := 1) (fun q q' => ?_)
  rw [ENNReal.coe_one, one_mul]
  exact measure_mono (fun u hu h => hu (congrArg φ h))

abbrev Dl (n : ℕ) := stdSimplex ℝ (Fin (n+1))

/-- weights -/
noncomputable def wt {n : ℕ} (q : St (Fin (n+1))) (hq : Measurable q.f) : Dl n :=
  ⟨fun l => mu.real (q.f ⁻¹' {l}), fun _ => measureReal_nonneg, by
    have h1 := MeasureTheory.sum_measureReal_preimage_singleton (μ := mu) (f := q.f) Finset.univ
      (fun y _ => hq (measurableSet_singleton y))
    rw [h1]; simp⟩

lemma wt_apply {n : ℕ} (q : St (Fin (n+1))) (hq : Measurable q.f) (l) : wt q hq l = mu.real (q.f ⁻¹' {l}) := rfl

lemma wt_map {n m : ℕ} (q : St (Fin (n+1))) (hq : Measurable q.f) (θ : Fin (n+1) → Fin (m+1)) :
    stdSimplex.map θ (wt q hq) = wt (q.post θ) ((measurable_of_finite θ).comp hq) := by
  ext l
  have h1 := MeasureTheory.sum_measureReal_preimage_singleton (μ := mu) (f := q.f)
    (Finset.univ.filter (fun k => θ k = l)) (fun y _ => hq (measurableSet_singleton y))
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine h1.trans ?_
  change _ = mu.real ((θ ∘ q.f) ⁻¹' {l})
  congr 1
  ext u; simp

lemma continuous_wt {n : ℕ} {Z : Type*} [TopologicalSpace Z] (F : Z → St (Fin (n+1))) (hF : Continuous F)
    (hm : ∀ z, Measurable (F z).f) : Continuous (fun z => wt (F z) (hm z)) := by
  refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have h1 := tendsto_iff_edist_tendsto_0.1 (hF.tendsto z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) (fun z' => ?_)
  rw [St.edist_def, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have a1 : (F z').f ⁻¹' {l} ⊆ (F z).f ⁻¹' {l} ∪ {u | (F z').f u ≠ (F z).f u} := by
    intro u hu
    by_cases h : (F z').f u = (F z).f u
    · left; simpa [← h] using hu
    · right; exact h
  have a2 : (F z).f ⁻¹' {l} ⊆ (F z').f ⁻¹' {l} ∪ {u | (F z').f u ≠ (F z).f u} := by
    intro u hu
    by_cases h : (F z').f u = (F z).f u
    · left; simpa [h] using hu
    · right; exact h
  have b1 := (measureReal_mono (μ := mu) a1).trans (measureReal_union_le _ _)
  have b2 := (measureReal_mono (μ := mu) a2).trans (measureReal_union_le _ _)
  change |mu.real _ - mu.real _| ≤ mu.real _
  rw [abs_le]; constructor <;> linarith

/-- running sums -/
noncomputable def Su {n : ℕ} (t : Dl n) (i : Fin (n+1)) : ℝ := ∑ k ∈ Finset.Iic i, t k

lemma Su_mono {n : ℕ} (t : Dl n) : Monotone (Su t) := fun i j h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 h) (fun k _ _ => stdSimplex.zero_le t k)
lemma Su_last {n : ℕ} (t : Dl n) : Su t (Fin.last n) = 1 := by
  rw [Su, ← stdSimplex.sum_eq_one t]; congr 1; ext k; simp [Fin.le_last]
lemma Su_nonneg {n : ℕ} (t : Dl n) (i) : 0 ≤ Su t i := Finset.sum_nonneg (fun k _ => stdSimplex.zero_le t k)
lemma Su_le_one {n : ℕ} (t : Dl n) (i) : Su t i ≤ 1 := by rw [← Su_last t]; exact Su_mono t (Fin.le_last _)
lemma continuous_Su {n : ℕ} (i : Fin (n+1)) : Continuous (fun t : Dl n => Su t i) := by
  refine continuous_finsetSum _ (fun k _ => ?_)
  exact (continuous_apply k).comp continuous_subtype_val

lemma exists_first {n : ℕ} (t : Dl n) (s : ℝ) (hs : s ≤ 1) : ∃ i, ∀ j, i ≤ j ↔ s ≤ Su t j := by
  classical
  have hne : (Finset.univ.filter (fun j => s ≤ Su t j)).Nonempty := ⟨Fin.last n, by simp [Su_last, hs]⟩
  refine ⟨Finset.min' _ hne, fun j => ⟨fun h => ?_, fun h => Finset.min'_le _ _ (by simp [h])⟩⟩
  have := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.trans (Su_mono t h)

noncomputable def io {n : ℕ} (t : Dl n) : St (Fin (n+1)) := ⟨fun u => (exists_first t u u.2.2).choose⟩

lemma io_le {n : ℕ} (t : Dl n) (u : UU) (j) : (io t).f u ≤ j ↔ (u:ℝ) ≤ Su t j :=
  (exists_first t u u.2.2).choose_spec j

lemma measurable_io {n : ℕ} (t : Dl n) : Measurable (io t).f := by
  refine measurable_of_Iic (fun j => ?_)
  have : (io t).f ⁻¹' Iic j = {u : UU | (u:ℝ) ≤ Su t j} := by ext u; simp [io_le]
  rw [this]
  exact measurableSet_le measurable_subtype_coe measurable_const

lemma mu_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : mu.real {u : UU | (u:ℝ) ≤ a} = a := by
  have : (Subtype.val '' {u : UU | (u:ℝ) ≤ a}) = Set.Ioc 0 a := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2.1, hu⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨x, h2, h3.trans h1⟩, h3, rfl⟩
  rw [measureReal_def, mu_apply, this]; simp [h0]

lemma dl_ext {n : ℕ} {t t' : Dl n} (h : ∀ i, Su t i = Su t' i) : t = t' := by
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have := h i
    rw [Su, Su, ← Finset.Iio_insert, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_congr rfl (fun k hk => ih k (Finset.mem_Iio.1 hk))] at this
    exact add_right_cancel this

lemma wt_io {n : ℕ} (t : Dl n) : wt (io t) (measurable_io t) = t := by
  apply dl_ext
  intro i
  have h1 := MeasureTheory.sum_measureReal_preimage_singleton (μ := mu) (f := (io t).f)
    (Finset.Iic i) (fun y _ => measurable_io t (measurableSet_singleton y))
  have : (io t).f ⁻¹' (Finset.Iic i) = {u : UU | (u:ℝ) ≤ Su t i} := by ext u; simp [io_le]
  rw [Su]
  refine h1.trans ?_
  rw [this, mu_le _ (Su_nonneg _ _) (Su_le_one _ _)]

lemma sum_lt_io {n : ℕ} (t : Dl n) (u : UU) : ∑ k ∈ Finset.Iio ((io t).f u), t k < u := by
  obtain ⟨i, hi⟩ : ∃ i, i = (io t).f u := ⟨_, rfl⟩
  rw [← hi]
  induction i using Fin.cases with
  | zero =>
    have : Finset.Iio (0 : Fin (n+1)) = ∅ := by ext; simp
    rw [this]; simpa using u.2.1
  | succ i =>
    have : Finset.Iio (i.succ) = Finset.Iic (i.castSucc) := by ext k; simp [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
    rw [this]
    have := (not_congr (io_le t u i.castSucc)).1 (by rw [← hi]; simp)
    exact not_le.1 this

lemma Su_map {n m : ℕ} (t : Dl n) (θ : Fin (n+1) → Fin (m+1)) (j) :
    Su (stdSimplex.map θ t) j = ∑ k with θ k ≤ j, t k := by
  rw [Su]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun k => θ k ≤ j)) (t := Finset.Iic j) (g := θ)
    (by intro k hk; simpa using hk)]
  refine Finset.sum_congr rfl (fun l hl => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; simpa using hl, h⟩, fun h => h.2⟩

lemma io_map {n m : ℕ} (t : Dl n) (θ : Fin (n+1) → Fin (m+1)) (hθ : Monotone θ) :
    io (stdSimplex.map θ t) = (io t).post θ := by
  refine St.ext (fun u => ?_)
  apply eq_of_forall_ge_iff
  intro j
  rw [io_le, Su_map]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have h2 := sum_lt_io t u
    refine absurd (h.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => stdSimplex.zero_le t k))) (not_le.2 h2)
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
    by_contra h3
    exact absurd ((hθ (not_lt.1 h3)).trans hk) (not_le.2 h')
  · intro h
    refine ((io_le t u _).1 le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => stdSimplex.zero_le t k))
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hk ⊢
    exact (hθ hk).trans h

lemma mu_between (a b : ℝ) : mu {u : UU | ¬ ((u:ℝ) ≤ a ↔ (u:ℝ) ≤ b)} ≤ ENNReal.ofReal |a - b| := by
  rw [mu_apply, ← Real.volume_uIoc]
  refine measure_mono ?_
  rintro x ⟨u, hu, rfl⟩
  simp only [mem_ofPred_eq, not_iff, not_le] at hu
  rw [Set.mem_uIoc]
  by_cases h : (u:ℝ) ≤ a
  · left
    refine ⟨?_, h⟩
    by_contra h'
    exact absurd h (not_le.2 (hu.2 (not_lt.1 h')))
  · right; exact ⟨not_le.1 h, hu.1 (not_le.1 h)⟩

lemma continuous_io {n : ℕ} : Continuous (io (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have h1 : Filter.Tendsto (fun t' : Dl n => ∑ i, ENNReal.ofReal |Su t' i - Su t i|) (𝓝 t) (𝓝 0) := by
    have : (0:ℝ≥0∞) = ∑ i : Fin (n+1), ENNReal.ofReal |Su t i - Su t i| := by simp
    rw [this]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact ((ENNReal.continuous_ofReal.comp (continuous_abs.comp ((continuous_Su i).sub continuous_const))).tendsto t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) (fun t' => ?_)
  rw [St.edist_def]
  calc mu {u | (io t').f u ≠ (io t).f u} ≤ mu (⋃ i ∈ (Finset.univ : Finset (Fin (n+1))), {u : UU | ¬ ((u:ℝ) ≤ Su t' i ↔ (u:ℝ) ≤ Su t i)}) := by
        refine measure_mono ?_
        intro u hu
        by_contra h
        simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not, Finset.mem_univ, forall_true_left] at h
        exact hu (eq_of_forall_ge_iff (fun j => by rw [io_le, io_le]; exact h j))
    _ ≤ ∑ i, mu {u : UU | ¬ ((u:ℝ) ≤ Su t' i ↔ (u:ℝ) ≤ Su t i)} := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mu_between _ _)

end OMAX
end

section
open CategoryTheory Set Topology Opposite
open scoped ENNReal unitInterval
namespace OMAX

/-- singular simplices -/
noncomputable def sg (Z : TopCat.{0}) (M : SimplexCategory) :
    (TopCat.toSSet.obj Z).obj (op M) ≃ C(Dl M.len, Z) := TopCat.toSSetObjEquiv Z (op M)

lemma sg_map {Z : TopCat.{0}} {M M' : SimplexCategory} (a : M' ⟶ M)
    (x : (TopCat.toSSet.obj Z).obj (op M)) (t : Dl M'.len) :
    sg Z M' ((TopCat.toSSet.obj Z).map a.op x) t = sg Z M x (stdSimplex.map a.toOrderHom t) := rfl

lemma sg_nat {Z W : TopCat.{0}} (f : Z ⟶ W) {M : SimplexCategory}
    (x : (TopCat.toSSet.obj Z).obj (op M)) (t : Dl M.len) :
    sg W M ((TopCat.toSSet.map f).app _ x) t = f (sg Z M x t) := rfl

/-- points of the realization -/
noncomputable def pt {X : SSet.{0}} {M : SimplexCategory} (x : X.obj (op M)) : C(Dl M.len, SSet.toTop.obj X) :=
  sg _ M ((sSetTopAdj.unit.app X).app _ x)

lemma pt_map {X : SSet.{0}} {M M' : SimplexCategory} (a : M' ⟶ M) (x : X.obj (op M)) (t : Dl M'.len) :
    pt (X.map a.op x) t = pt x (stdSimplex.map a.toOrderHom t) := by
  have h := hom_nat (sSetTopAdj.unit.app X) a.op x
  exact (congrArg (fun z => sg _ M' z t) h).trans (sg_map a _ t)

lemma pt_nat {X Y : SSet.{0}} (f : X ⟶ Y) {M : SimplexCategory} (x : X.obj (op M)) (t : Dl M.len) :
    (SSet.toTop.map f) (pt x t) = pt (f.app _ x) t := by
  have h := sSetTopAdj.unit.naturality f
  have h2 := congrArg (fun k : X ⟶ TopCat.toSSet.obj (SSet.toTop.obj Y) => sg _ M (k.app (op M) x) t) h
  exact h2.symm

/-- maps out of a realization -/
noncomputable def dsc {X : SSet.{0}} {Z : TopCat.{0}} (k : X ⟶ TopCat.toSSet.obj Z) : SSet.toTop.obj X ⟶ Z :=
  (sSetTopAdj.homEquiv X Z).symm k

lemma dsc_pt {X : SSet.{0}} {Z : TopCat.{0}} (k : X ⟶ TopCat.toSSet.obj Z) {M : SimplexCategory}
    (x : X.obj (op M)) (t : Dl M.len) : dsc k (pt x t) = sg Z M (k.app _ x) t := by
  have h : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (dsc k) = k := by
    have := (sSetTopAdj.homEquiv X Z).apply_symm_apply k
    rw [Adjunction.homEquiv_unit] at this; exact this
  have h2 := congrArg (fun k : X ⟶ TopCat.toSSet.obj Z => sg _ M (k.app (op M) x) t) h
  exact h2

lemma top_ext {X : SSet.{0}} {Z : TopCat.{0}} {f g : SSet.toTop.obj X ⟶ Z}
    (h : ∀ (M : SimplexCategory) (x : X.obj (op M)) (t : Dl M.len), f (pt x t) = g (pt x t)) : f = g := by
  apply (sSetTopAdj.homEquiv X Z).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine hom_ext' (fun n x => ?_)
  induction n using Opposite.rec with
  | op M =>
    apply (sg Z M).injective
    ext t
    exact h M x t

/-- maps into a singular set -/
noncomputable def toSing {X : SSet.{0}} {Z : TopCat.{0}} (φ : ∀ M : SimplexCategory, X.obj (op M) → C(Dl M.len, Z))
    (h : ∀ (M M' : SimplexCategory) (a : M' ⟶ M) (x : X.obj (op M)) (t : Dl M'.len),
      φ M' (X.map a.op x) t = φ M x (stdSimplex.map a.toOrderHom t)) : X ⟶ TopCat.toSSet.obj Z :=
  mkHom (fun n x => (sg Z n.unop).symm (φ n.unop x)) (by
    intro n m θ x
    apply (sg Z m.unop).injective
    ext t
    rw [Equiv.apply_symm_apply]
    refine (h _ _ θ.unop x t).trans ?_
    refine Eq.trans ?_ (sg_map θ.unop _ t).symm
    rw [Equiv.apply_symm_apply])

lemma toSing_sg {X : SSet.{0}} {Z : TopCat.{0}} (φ : ∀ M : SimplexCategory, X.obj (op M) → C(Dl M.len, Z)) (h)
    (M) (x : X.obj (op M)) : sg Z M ((toSing φ h).app _ x) = φ M x := by
  exact (sg Z M).apply_symm_apply _

/-- monotone retraction onto a subset -/
lemma exists_retr {N : ℕ} (A : Fin (N+1) → Prop) (hA : ∃ k, A k) :
    ∃ e : Fin (N+1) →o Fin (N+1), (∀ k, A (e k)) ∧ ∀ k, A k → e k = k := by
  classical
  have h0 : (Finset.univ.filter A).Nonempty := by obtain ⟨k, hk⟩ := hA; exact ⟨k, by simp [hk]⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Finset.min' _ h0 := ⟨_, rfl⟩
  have hmA : A m := by
    have := Finset.min'_mem _ h0
    rw [← hm] at this; simpa using this
  have hmin : ∀ k, A k → m ≤ k := fun k hk => by rw [hm]; exact Finset.min'_le _ _ (by simp [hk])
  let S : Fin (N+1) → Finset (Fin (N+1)) := fun k => insert m (Finset.univ.filter (fun l => A l ∧ l ≤ k))
  have hS : ∀ k, (S k).Nonempty := fun k => ⟨m, by simp [S]⟩
  have hSA : ∀ k l, l ∈ S k → A l := by
    intro k l hl
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rcases hl with rfl | h
    · exact hmA
    · exact h.1
  refine ⟨⟨fun k => (S k).max' (hS k), ?_⟩, fun k => hSA k _ (Finset.max'_mem (S k) (hS k)), ?_⟩
  · intro k k' h
    refine Finset.max'_le (S k) (hS k) _ ?_
    intro l hl
    refine Finset.le_max' (S k') l ?_
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.imp id (fun hl => ⟨hl.1, hl.2.trans h⟩)
  · intro k hk
    refine le_antisymm (Finset.max'_le (S k) (hS k) _ ?_) (Finset.le_max' (S k) k (by simp [S, hk]))
    intro l hl
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rcases hl with rfl | h
    · exact hmin k hk
    · exact h.2

instance : Nonempty UU := ⟨⟨1, by simp⟩⟩

/-- simplicial homotopies, unbundled -/
structure SH {X Y : SSet.{0}} (f g : X ⟶ Y) where
  h : ∀ M : SimplexCategory, X.obj (op M) → (Fin (M.len+1) →o Fin 2) → Y.obj (op M)
  nat : ∀ (M M' : SimplexCategory) (a : M' ⟶ M) x χ, h M' (X.map a.op x) (χ.comp a.toOrderHom) = Y.map a.op (h M x χ)
  zero : ∀ M x, h M x ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ = f.app _ x
  one : ∀ M x, h M x ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ = g.app _ x

section
variable {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SH f g)

lemma SH.indep {M : SimplexCategory} (x : X.obj (op M)) {N : ℕ} (a a' : Fin (N+1) →o Fin (M.len+1))
    (χ χ' : Fin (N+1) →o Fin 2) (q : St (Fin (N+1))) (hq : Measurable q.f)
    (h1 : ∀ u, a (q.f u) = a' (q.f u)) (h2 : ∀ u, χ (q.f u) = χ' (q.f u)) :
    pt (H.h (.mk N) (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk N) (b := M) a)) x) χ) (wt q hq) =
    pt (H.h (.mk N) (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk N) (b := M) a')) x) χ') (wt q hq) := by
  obtain ⟨u0⟩ : Nonempty UU := inferInstance
  obtain ⟨e, he1, he2⟩ := exists_retr (fun k => a k = a' k ∧ χ k = χ' k) ⟨q.f u0, h1 _, h2 _⟩
  have e1 : q.post e = q := by
    refine St.ext (fun u => ?_); exact he2 _ ⟨h1 u, h2 u⟩
  have e2 : stdSimplex.map e (wt q hq) = wt q hq := by
    rw [wt_map]; congr 1
  let E : SimplexCategory.mk N ⟶ SimplexCategory.mk N := SimplexCategory.Hom.mk e
  have key : ∀ (b : Fin (N+1) →o Fin (M.len+1)) (ψ : Fin (N+1) →o Fin 2),
      pt (H.h (.mk N) (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk N) (b := M) b)) x) ψ) (wt q hq) =
      pt (H.h (.mk N) (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk N) (b := M) (b.comp e))) x) (ψ.comp e)) (wt q hq) := by
    intro b ψ
    conv_lhs => rw [← e2]
    refine (pt_map E _ _).symm.trans ?_
    rw [← H.nat]
    congr 2
    rw [← X.map_comp_apply]
    rfl
  rw [key a χ, key a' χ']
  have e3 : a.comp e = a'.comp e := by ext k : 2; exact (he1 k).1
  have e4 : χ.comp e = χ'.comp e := by ext k : 2; exact (he1 k).2
  rw [e3, e4]

/-- shuffles -/
def sI {n : ℕ} (i : Fin (n+1)) : Fin (n+2) →o Fin (n+1) := ⟨i.predAbove, Fin.predAbove_right_monotone i⟩
def cI {n : ℕ} (i : Fin (n+1)) : Fin (n+2) →o Fin 2 := ⟨fun k => if k ≤ i.castSucc then 0 else 1, by
  intro k k' h
  by_cases h1 : k' ≤ i.castSucc
  · simp [h1, h.trans h1]
  · simp only [h1, if_false]; exact Fin.le_last _⟩

lemma cI_apply {n : ℕ} (i : Fin (n+1)) (k) : cI i k = if k ≤ i.castSucc then 0 else 1 := rfl

open Classical in
noncomputable def qq {n : ℕ} (p : Dl n × I) : St (Fin (n+2)) :=
  ⟨fun u => if (u:ℝ) ≤ p.2 then ((io p.1).f u).castSucc else ((io p.1).f u).succ⟩

lemma measurable_qq {n : ℕ} (p : Dl n × I) : Measurable (qq p).f := by
  refine Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const) ?_ ?_
  · exact (measurable_of_finite Fin.castSucc).comp (measurable_io _)
  · exact (measurable_of_finite Fin.succ).comp (measurable_io _)

lemma continuous_qq {n : ℕ} : Continuous (qq (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have h1 : Filter.Tendsto (fun p' : Dl n × I => edist (io p'.1) (io p.1) + ENNReal.ofReal |(p'.2:ℝ) - p.2|) (𝓝 p) (𝓝 0) := by
    have : (0:ℝ≥0∞) = 0 + ENNReal.ofReal |(p.2:ℝ) - p.2| := by simp
    rw [this]
    refine Filter.Tendsto.add ?_ ?_
    · exact tendsto_iff_edist_tendsto_0.1 ((continuous_io.comp continuous_fst).tendsto p)
    · exact ((ENNReal.continuous_ofReal.comp (continuous_abs.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).tendsto p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) (fun p' => ?_)
  refine le_trans ?_ (add_le_add le_rfl (mu_between _ _))
  refine (MeasureTheory.measure_mono ?_).trans (MeasureTheory.measure_union_le _ _)
  intro u hu
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  apply hu
  simp only [qq, h.1, h.2]

def Vd {n : ℕ} (i : Fin (n+1)) (p : Dl n × I) : Prop := (∀ k, k < i → Su p.1 k ≤ p.2) ∧ (p.2:ℝ) ≤ Su p.1 i

lemma exists_Vd {n : ℕ} (p : Dl n × I) : ∃ i, Vd i p := by
  obtain ⟨i, hi⟩ := exists_first p.1 p.2 p.2.2.2
  refine ⟨i, fun k hk => ?_, (hi i).1 le_rfl⟩
  exact (not_le.1 ((not_congr (hi k)).1 (not_le.2 hk))).le

lemma closed_Vd {n : ℕ} (i : Fin (n+1)) : IsClosed {p : Dl n × I | Vd i p} := by
  have hs : Continuous (fun p : Dl n × I => (p.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have hk : ∀ k, Continuous (fun p : Dl n × I => Su p.1 k) := fun k => (continuous_Su k).comp continuous_fst
  have : {p : Dl n × I | Vd i p} = (⋂ k, ⋂ (_ : k < i), {p | Su p.1 k ≤ p.2}) ∩ {p | (p.2:ℝ) ≤ Su p.1 i} := by
    ext p; simp [Vd]
  rw [this]
  exact (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (hk k) hs).inter (isClosed_le hs (hk i))

lemma sI_qq {n : ℕ} {i : Fin (n+1)} {p : Dl n × I} (h : Vd i p) (u : UU) : sI i ((qq p).f u) = (io p.1).f u := by
  by_cases hu : (u:ℝ) ≤ p.2
  · have h1 : (io p.1).f u ≤ i := (io_le _ _ _).2 (hu.trans h.2)
    simp only [qq, hu, if_true, sI]
    exact Fin.predAbove_castSucc_of_le _ _ h1
  · have h1 : i ≤ (io p.1).f u := by
      by_contra h'
      exact hu (((io_le _ _ _).1 le_rfl).trans (h.1 _ (not_le.1 h')))
    simp only [qq, hu, if_false, sI]
    exact Fin.predAbove_succ_of_le _ _ h1

open Classical in
lemma cI_qq {n : ℕ} {i : Fin (n+1)} {p : Dl n × I} (h : Vd i p) (u : UU) :
    cI i ((qq p).f u) = if (u:ℝ) ≤ p.2 then 0 else 1 := by
  by_cases hu : (u:ℝ) ≤ p.2
  · have h1 : (io p.1).f u ≤ i := (io_le _ _ _).2 (hu.trans h.2)
    simp [qq, hu, cI_apply, h1]
  · have h1 : i ≤ (io p.1).f u := by
      by_contra h'
      exact hu (((io_le _ _ _).1 le_rfl).trans (h.1 _ (not_le.1 h')))
    have h2 : ¬ ((io p.1).f u).succ ≤ i.castSucc := by
      rw [not_le, Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]
      exact Nat.lt_succ_of_le h1
    simp [qq, hu, cI_apply, h2]

/-- the value on the i-th prism -/
noncomputable def SH.P {M : SimplexCategory} (x : X.obj (op M)) (i : Fin (M.len+1)) (p : Dl M.len × I) :
    SSet.toTop.obj Y :=
  pt (H.h (.mk (M.len+1)) (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk (M.len+1)) (b := M) (sI i))) x) (cI i))
    (wt (qq p) (measurable_qq p))

lemma SH.P_indep {M : SimplexCategory} (x : X.obj (op M)) {i j : Fin (M.len+1)} {p : Dl M.len × I}
    (hi : Vd i p) (hj : Vd j p) : H.P x i p = H.P x j p :=
  H.indep x _ _ _ _ _ _ (fun u => by rw [sI_qq hi, sI_qq hj]) (fun u => by rw [cI_qq hi, cI_qq hj])

noncomputable def SH.V {M : SimplexCategory} (x : X.obj (op M)) (p : Dl M.len × I) : SSet.toTop.obj Y :=
  H.P x (exists_Vd p).choose p

lemma SH.V_eq {M : SimplexCategory} (x : X.obj (op M)) {i : Fin (M.len+1)} {p : Dl M.len × I} (hi : Vd i p) :
    H.V x p = H.P x i p := H.P_indep x (exists_Vd p).choose_spec hi

lemma SH.continuous_V {M : SimplexCategory} (x : X.obj (op M)) : Continuous (H.V x) := by
  refine LocallyFinite.continuous (f := fun i => {p | Vd i p}) (locallyFinite_of_finite _) ?_ (fun i => closed_Vd i) ?_
  · ext p; simpa using exists_Vd p
  · intro i
    refine ContinuousOn.congr (f := H.P x i) (Continuous.continuousOn ?_) (fun p hp => H.V_eq x hp)
    exact (pt _).continuous.comp (continuous_wt _ continuous_qq measurable_qq)

open Classical in
lemma SH.V_nat {M M' : SimplexCategory} (a : M' ⟶ M) (x : X.obj (op M)) (t : Dl M'.len) (s : I) :
    H.V (X.map a.op x) (t, s) = H.V x (stdSimplex.map a.toOrderHom t, s) := by
  obtain ⟨i, hi⟩ := exists_Vd (t, s)
  obtain ⟨j, hj⟩ := exists_Vd (stdSimplex.map a.toOrderHom t, s)
  rw [H.V_eq _ hi, H.V_eq _ hj]
  -- lift of a
  let ah : Fin (M'.len+1+1) →o Fin (M.len+1+1) :=
    ⟨fun k => if k ≤ i.castSucc then (a.toOrderHom (sI i k)).castSucc else (a.toOrderHom (sI i k)).succ, by
      intro k k' h
      have h0 : a.toOrderHom (sI i k) ≤ a.toOrderHom (sI i k') := a.toOrderHom.monotone ((sI i).monotone h)
      by_cases h1 : k' ≤ i.castSucc
      · simp only [h1, h.trans h1, if_true]; exact h0
      · by_cases h2 : k ≤ i.castSucc
        · simp only [h1, h2, if_true, if_false]
          exact (Fin.castSucc_le_castSucc_iff.2 h0).trans (Fin.castSucc_le_succ _)
        · simp only [h1, h2, if_false]; exact Fin.succ_le_succ_iff.2 h0⟩
  have hah : ∀ k, ah k = if k ≤ i.castSucc then (a.toOrderHom (sI i k)).castSucc else (a.toOrderHom (sI i k)).succ := fun _ => rfl
  have q1 : qq (stdSimplex.map a.toOrderHom t, s) = (qq (t, s)).post ah := by
    refine St.ext (fun u => ?_)
    have e1 := sI_qq hi u
    have e2 := cI_qq hi u
    have e3 : (io (stdSimplex.map a.toOrderHom t)).f u = a.toOrderHom ((io t).f u) := by
      rw [io_map _ _ a.toOrderHom.monotone]; rfl
    change _ = ah ((qq (t, s)).f u)
    rw [hah, e1]
    rw [cI_apply] at e2
    by_cases hu : (u:ℝ) ≤ s
    · simp only [hu, if_true] at e2
      have : (qq (t, s)).f u ≤ i.castSucc := by by_contra h; simp [h] at e2
      rw [if_pos this]; simp only [qq, hu, if_true, e3]
    · simp only [hu, if_false] at e2
      have : ¬ (qq (t, s)).f u ≤ i.castSucc := by intro h; simp [h] at e2
      rw [if_neg this]; simp only [qq, hu, if_false, e3]
  have q2 : wt (qq (stdSimplex.map a.toOrderHom t, s)) (measurable_qq _) = stdSimplex.map ah (wt (qq (t, s)) (measurable_qq _)) := by
    rw [wt_map]; congr 1
  let A : SimplexCategory.mk (M'.len+1) ⟶ SimplexCategory.mk (M.len+1) := SimplexCategory.Hom.mk ah
  have q3 : H.P x j (stdSimplex.map a.toOrderHom t, s) = pt (H.h (.mk (M'.len+1))
      (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk (M'.len+1)) (b := M) ((sI j).comp ah))) x) ((cI j).comp ah))
      (wt (qq (t, s)) (measurable_qq _)) := by
    rw [SH.P, q2]
    refine (pt_map A _ _).symm.trans ?_
    rw [← H.nat]
    congr 2
    rw [← X.map_comp_apply]
    rfl
  have q4 : H.P (X.map a.op x) i (t, s) = pt (H.h (.mk (M'.len+1))
      (X.map (Quiver.Hom.op (SimplexCategory.Hom.mk (a := .mk (M'.len+1)) (b := M) (a.toOrderHom.comp (sI i)))) x) (cI i))
      (wt (qq (t, s)) (measurable_qq _)) := by
    rw [SH.P]
    congr 2
    rw [← X.map_comp_apply]
    rfl
  rw [q3, q4]
  refine H.indep x _ _ _ _ _ _ (fun u => ?_) (fun u => ?_)
  · have e1 : ah ((qq (t, s)).f u) = (qq (stdSimplex.map a.toOrderHom t, s)).f u := by rw [q1]; rfl
    simp only [OrderHom.comp_coe, Function.comp_apply, e1]
    rw [sI_qq hi, sI_qq hj, io_map _ _ a.toOrderHom.monotone]; rfl
  · have e1 : ah ((qq (t, s)).f u) = (qq (stdSimplex.map a.toOrderHom t, s)).f u := by rw [q1]; rfl
    simp only [OrderHom.comp_coe, Function.comp_apply, e1]
    rw [cI_qq hi, cI_qq hj]

lemma SH.V_zero {M : SimplexCategory} (x : X.obj (op M)) (t : Dl M.len) : H.V x (t, 0) = pt (g.app _ x) t := by
  have h0 : Vd 0 (t, (0:I)) := ⟨fun k hk => absurd hk (by simp), Su_nonneg _ _⟩
  rw [H.V_eq _ h0, SH.P]
  have := H.indep x (sI 0) (sI 0) (cI 0) ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ (qq (t, 0)) (measurable_qq _) (fun _ => rfl)
    (fun u => by
      rw [cI_qq h0]
      have : ¬ (u:ℝ) ≤ ((t, (0:I)) : Dl M.len × I).2 := by simpa using u.2.1
      rw [if_neg this]; rfl)
  refine this.trans ?_
  rw [H.one, hom_nat]
  refine (pt_map _ _ _).trans ?_
  congr 1
  refine Eq.trans ?_ (wt_io t)
  refine (wt_map _ _ _).trans ?_
  congr 1
  refine St.ext (fun u => ?_); exact sI_qq h0 u

lemma SH.V_one {M : SimplexCategory} (x : X.obj (op M)) (t : Dl M.len) : H.V x (t, 1) = pt (f.app _ x) t := by
  have h0 : Vd (Fin.last _) (t, (1:I)) := ⟨fun k hk => Su_le_one _ _, by rw [Su_last]; simp⟩
  rw [H.V_eq _ h0, SH.P]
  have := H.indep x (sI (Fin.last _)) (sI (Fin.last _)) (cI (Fin.last _)) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ (qq (t, 1)) (measurable_qq _) (fun _ => rfl)
    (fun u => by
      rw [cI_qq h0]
      have : (u:ℝ) ≤ ((t, (1:I)) : Dl M.len × I).2 := by simpa using u.2.2
      rw [if_pos this]; rfl)
  refine this.trans ?_
  rw [H.zero, hom_nat]
  refine (pt_map _ _ _).trans ?_
  congr 1
  refine Eq.trans ?_ (wt_io t)
  refine (wt_map _ _ _).trans ?_
  congr 1
  refine St.ext (fun u => ?_); exact sI_qq h0 u

include H in
theorem SH.homotopic : ContinuousMap.Homotopic (SSet.toTop.map f).hom (SSet.toTop.map g).hom := by
  let K : SSet.toTop.obj X ⟶ TopCat.of C(I, SSet.toTop.obj Y) := dsc (toSing (Z := TopCat.of C(I, SSet.toTop.obj Y))
    (fun M x => ContinuousMap.curry ⟨H.V x, H.continuous_V x⟩)
    (fun M M' a x t => by ext s; exact H.V_nat a x t s))
  have hK : ∀ (M : SimplexCategory) (x : X.obj (op M)) (t : Dl M.len) (s : I),
      (K (pt x t) : C(I, SSet.toTop.obj Y)) s = H.V x (t, s) := by
    intro M x t s
    have := dsc_pt (toSing (Z := TopCat.of C(I, SSet.toTop.obj Y))
      (fun M x => ContinuousMap.curry ⟨H.V x, H.continuous_V x⟩)
      (fun M M' a x t => by ext s; exact H.V_nat a x t s)) x t
    rw [toSing_sg] at this
    exact congrArg (fun k : C(I, SSet.toTop.obj Y) => k s) this
  have hc : ∀ s : I, Continuous (fun z => (K z : C(I, SSet.toTop.obj Y)) s) := fun s =>
    (continuous_eval_const (F := C(I, SSet.toTop.obj Y)) s).comp K.hom.continuous
  have h0 : TopCat.ofHom ⟨_, hc 0⟩ = SSet.toTop.map g := top_ext (fun M x t => by
    rw [pt_nat]; exact (hK M x t 0).trans (H.V_zero x t))
  have h1 : TopCat.ofHom ⟨_, hc 1⟩ = SSet.toTop.map f := top_ext (fun M x t => by
    rw [pt_nat]; exact (hK M x t 1).trans (H.V_one x t))
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => (K p.2 : C(I, SSet.toTop.obj Y)) p.1, ?_⟩, ?_, ?_⟩⟩
  · exact (K.hom.continuous.comp continuous_snd).eval continuous_fst
  · intro z; exact congrArg (fun k : SSet.toTop.obj X ⟶ SSet.toTop.obj Y => k z) h0
  · intro z; exact congrArg (fun k : SSet.toTop.obj X ⟶ SSet.toTop.obj Y => k z) h1
end

end OMAX
end

section
open CategoryTheory Set Topology Opposite
open scoped ENNReal unitInterval
namespace OMAX

variable (Γ : Gd)

/-- step functions with values in one component -/
def LL := {q : St (Γ.G × Γ.Ob) // ∀ u v, Γ.H (q.f u).2 (q.f v).2 ((q.f u).1⁻¹ * (q.f v).1)}

noncomputable instance : PseudoEMetricSpace (LL Γ) := inferInstanceAs (PseudoEMetricSpace {q : St (Γ.G × Γ.Ob) // _})

variable {Γ}
def LL.f (q : LL Γ) (u : UU) : Γ.G × Γ.Ob := q.1.f u

lemma LL.ext' {q q' : LL Γ} (h : ∀ u, q.f u = q'.f u) : q = q' := by
  apply Subtype.ext; refine St.ext (fun u => ?_); exact h u

lemma LL.edist_def (q q' : LL Γ) : edist q q' = mu {u | q.f u ≠ q'.f u} := rfl

instance : MulAction Γ.G (LL Γ) where
  smul g q := ⟨⟨fun u => (g * (q.f u).1, (q.f u).2)⟩, fun u v => by
    have := q.2 u v
    simpa [LL.f, mul_assoc] using this⟩
  one_smul q := LL.ext' (fun u => by change (1 * _, _) = _; simp)
  mul_smul g h q := LL.ext' (fun u => by change (g * h * _, _) = (g * (h * _), _); rw [mul_assoc]; rfl)

lemma LL.smul_f (g : Γ.G) (q : LL Γ) (u : UU) : (g • q).f u = (g * (q.f u).1, (q.f u).2) := rfl

lemma LL.exists_eq {q q' : LL Γ} (h : edist q q' < 1) : ∃ u, q.f u = q'.f u := by
  by_contra h'
  push Not at h'
  rw [LL.edist_def] at h
  have : {u | q.f u ≠ q'.f u} = univ := by ext u; simp [h' u]
  rw [this, MeasureTheory.measure_univ] at h
  exact lt_irrefl _ h

instance : ContinuousConstSMul Γ.G (LL Γ) where
  continuous_const_smul g := by
    refine LipschitzWith.continuous (K := 1) (fun q q' => ?_)
    rw [ENNReal.coe_one, one_mul, LL.edist_def, LL.edist_def]
    refine MeasureTheory.measure_mono ?_
    intro u hu h
    apply hu
    change (g • q).f u = (g • q').f u
    rw [LL.smul_f, LL.smul_f]
    change q.f u = q'.f u at h
    rw [h]

variable (Γ) in
abbrev BB := MulAction.orbitRel.Quotient Γ.G (LL Γ)

variable (Γ) in
def pB' : LL Γ → BB Γ := Quotient.mk _

lemma pB'_eq {q q' : LL Γ} : pB' Γ q = pB' Γ q' ↔ q ∈ MulAction.orbit Γ.G q' := Quotient.eq''

lemma pB'_smul (g : Γ.G) (q : LL Γ) : pB' Γ (g • q) = pB' Γ q := pB'_eq.2 ⟨g, rfl⟩

lemma isQC : IsQuotientCoveringMap (pB' Γ) Γ.G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := pB'_eq
  disjoint e := by
    refine ⟨Metric.eball e (1/2), Metric.eball_mem_nhds e (by simp), ?_⟩
    rintro g ⟨_, ⟨x, hx, rfl⟩, hx'⟩
    have h1 : edist (g • x) x < 1 := by
      refine (edist_triangle _ e _).trans_lt ?_
      rw [Metric.mem_eball] at hx hx'
      have := ENNReal.add_lt_add hx' (by rwa [edist_comm] at hx : edist e x < 1/2)
      rwa [ENNReal.add_halves] at this
    obtain ⟨u, hu⟩ := LL.exists_eq h1
    rw [LL.smul_f] at hu
    have := congrArg Prod.fst hu
    simpa using this

lemma cov : IsCoveringMap (pB' Γ) := isQC.isCoveringMap

def u1 : UU := ⟨1, by simp⟩

/-- values at 1 of q and q' are related -/
def Rl (q q' : LL Γ) : Prop := Γ.H (q.f u1).2 (q'.f u1).2 ((q.f u1).1⁻¹ * (q'.f u1).1)

lemma Rl.trans {q q' q'' : LL Γ} (h : Rl q q') (h' : Rl q' q'') : Rl q q'' := by
  have := Γ.mul h h'; simpa [Rl, mul_assoc] using this
lemma Rl.symm {q q' : LL Γ} (h : Rl q q') : Rl q' q := by
  have := Γ.inv h; simpa [Rl, mul_assoc] using this
lemma Rl.of_lt {q q' : LL Γ} (h : edist q q' < 1) : Rl q q' := by
  obtain ⟨u, hu⟩ := LL.exists_eq h
  have h1 := q.2 u1 u
  have h2 := q'.2 u u1
  change Γ.H (q.f u1).2 (q.f u).2 ((q.f u1).1⁻¹ * (q.f u).1) at h1
  change Γ.H (q'.f u).2 (q'.f u1).2 ((q'.f u).1⁻¹ * (q'.f u1).1) at h2
  rw [← hu] at h2
  have := Γ.mul h1 h2
  simpa [Rl, mul_assoc] using this

lemma Rl.conn {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (φ : C(A, LL Γ)) (a a' : A) : Rl (φ a) (φ a') := by
  have hn : ∀ x : A, ∀ᶠ y in 𝓝 x, Rl (φ x) (φ y) := by
    intro x
    have : φ ⁻¹' (Metric.eball (φ x) 1) ∈ 𝓝 x := φ.continuous.continuousAt (Metric.eball_mem_nhds _ (by simp))
    filter_upwards [this] with y hy
    exact (Rl.of_lt hy).symm
  have hc : IsClopen {x | Rl (φ a) (φ x)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hn x] with y hy h
      exact hx (h.trans hy.symm)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hn x] with y hy
      exact Rl.trans hx hy
  have := hc.eq_univ ⟨a, Rl.of_lt (by simp)⟩
  exact (this ▸ mem_univ a' : a' ∈ {x | Rl (φ a) (φ x)})

/-- label -/
def lab : BB Γ → Γ.Ob := Quotient.lift (fun q => (q.f u1).2) (by
  rintro q q' ⟨g, rfl⟩; rfl)

lemma lab_mk (q : LL Γ) : lab (pB' Γ q) = (q.f u1).2 := rfl

section
variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']

lemma lift_unique [PreconnectedSpace A] (φ ψ : C(A, LL Γ)) (h : ∀ a, pB' Γ (φ a) = pB' Γ (ψ a)) (a a' : A) :
    ((φ a).f u1).1⁻¹ * ((φ a').f u1).1 = ((ψ a).f u1).1⁻¹ * ((ψ a').f u1).1 := by
  obtain ⟨g, hg⟩ := pB'_eq.1 (h a)
  have h1 : (fun x => g • ψ x) = φ := by
    refine cov.eq_of_comp_eq (ψ.continuous.const_smul g) φ.continuous ?_ a hg
    funext x; simp only [Function.comp, pB'_smul]; exact (h x).symm
  have h2 : ∀ x, φ x = g • ψ x := fun x => (congrFun h1 x).symm
  rw [h2, h2, LL.smul_f, LL.smul_f]
  simp [mul_assoc]

lemma exists_lift [ContractibleSpace A] [LocallyPathConnectedSpace A] (φ : C(A, BB Γ)) :
    ∃ ψ : C(A, LL Γ), ∀ a, pB' Γ (ψ a) = φ a := by
  obtain ⟨a0⟩ : Nonempty A := inferInstance
  obtain ⟨e0, he⟩ := Quotient.exists_rep (φ a0)
  obtain ⟨F, hF, -⟩ := cov.existsUnique_continuousMap_lifts φ a0 e0 he
  exact ⟨F, fun a => congrFun hF.2 a⟩

variable [ContractibleSpace A] [LocallyPathConnectedSpace A] [ContractibleSpace A'] [LocallyPathConnectedSpace A']

noncomputable def hol (φ : C(A, BB Γ)) (a a' : A) : Γ.G :=
  (((exists_lift φ).choose a).f u1).1⁻¹ * (((exists_lift φ).choose a').f u1).1

lemma hol_eq (φ : C(A, BB Γ)) (ψ : C(A, LL Γ)) (h : ∀ a, pB' Γ (ψ a) = φ a) (a a' : A) :
    hol φ a a' = ((ψ a).f u1).1⁻¹ * ((ψ a').f u1).1 :=
  lift_unique _ _ (fun a => by rw [(exists_lift φ).choose_spec, h]) _ _

lemma hol_mul (φ : C(A, BB Γ)) (a a' a'' : A) : hol φ a a' * hol φ a' a'' = hol φ a a'' := by
  simp [hol, mul_assoc]

lemma hol_mem (φ : C(A, BB Γ)) (a a' : A) : Γ.H (lab (φ a)) (lab (φ a')) (hol φ a a') := by
  have h := (exists_lift φ).choose_spec
  rw [← h a, ← h a']
  exact Rl.conn (exists_lift φ).choose a a'

lemma hol_comp (φ : C(A, BB Γ)) (r : C(A', A)) (a a' : A') : hol (φ.comp r) a a' = hol φ (r a) (r a') := by
  obtain ⟨ψ, hψ⟩ := exists_lift φ
  rw [hol_eq φ ψ hψ, hol_eq (φ.comp r) (ψ.comp r) (fun a => hψ (r a))]; rfl
end

instance (n : ℕ) : ContractibleSpace (Dl n) :=
  (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace ⟨_, (Classical.arbitrary (Dl n)).2⟩
instance (n : ℕ) : LocallyPathConnectedSpace (Dl n) :=
  (convex_stdSimplex ℝ (Fin (n+1))).locallyPathConnectedSpace
instance : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
instance : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩

end OMAX
end

section
open CategoryTheory Set Topology Opposite
open scoped ENNReal unitInterval
namespace OMAX
variable {Γ : Gd}

/-- the step function of a simplex of the nerve -/
noncomputable def NS.st {n : ℕ} (z : NS Γ n) (q : St (Fin (n+1))) : LL Γ :=
  ⟨q.post (fun k => (z.g 0 k, z.o k)), fun u v => by
    have := z.mem (q.f u) (q.f v)
    simpa [St.post, z.g_inv, z.mul] using this⟩

lemma NS.st_f {n : ℕ} (z : NS Γ n) (q : St (Fin (n+1))) (u) : (z.st q).f u = (z.g 0 (q.f u), z.o (q.f u)) := rfl

lemma NS.continuous_st {n : ℕ} (z : NS Γ n) : Continuous z.st :=
  (St.continuous_post _).subtype_mk _

noncomputable def NS.cs {n : ℕ} (z : NS Γ n) : C(Dl n, LL Γ) := ⟨fun t => z.st (io t), z.continuous_st.comp continuous_io⟩

variable (Γ) in
noncomputable abbrev BT : TopCat.{0} := TopCat.of (BB Γ)

variable (Γ) in
noncomputable def jj : N Γ ⟶ TopCat.toSSet.obj (BT Γ) :=
  toSing (fun M (z : NS Γ M.len) => (⟨_, cov.continuous⟩ : C(LL Γ, BB Γ)).comp z.cs) (by
    intro M M' a z t
    change NS Γ M.len at z
    change pB' Γ ((NS.pull (fun i => a.toOrderHom i) z).st (io t)) = pB' Γ (z.st (io (stdSimplex.map a.toOrderHom t)))
    rw [io_map _ _ a.toOrderHom.monotone, ← pB'_smul (z.g 0 (a.toOrderHom 0))]
    congr 1
    refine LL.ext' (fun u => ?_)
    refine Prod.ext ?_ rfl
    exact z.mul _ _ _)

/-- holonomy of simplices -/
noncomputable def rN {n : ℕ} (φ : C(Dl n, BB Γ)) : NS Γ n where
  o k := lab (φ (stdSimplex.vertex k))
  g k l := hol φ (stdSimplex.vertex k) (stdSimplex.vertex l)
  mul _ _ _ := hol_mul _ _ _ _
  mem _ _ := hol_mem _ _ _

lemma rN_nat {M M' : SimplexCategory} (a : M' ⟶ M) (φ : C(Dl M.len, BB Γ)) (φ' : C(Dl M'.len, BB Γ))
    (h : ∀ t, φ' t = φ (stdSimplex.map a.toOrderHom t)) : rN φ' = NS.pull (fun i => a.toOrderHom i) (rN φ) := by
  have : φ' = φ.comp ⟨_, stdSimplex.continuous_map a.toOrderHom⟩ := by ext t; exact h t
  subst this
  refine NS.ext (funext fun k => ?_) (funext fun k => funext fun l => ?_)
  · simp only [rN, NS.pull, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  · simp only [rN, NS.pull]
    rw [hol_comp]
    simp only [ContinuousMap.coe_mk, stdSimplex.map_vertex]

variable (Γ) in
noncomputable def rr : TopCat.toSSet.obj (BT Γ) ⟶ N Γ :=
  mkHom (fun n x => rN (sg (BT Γ) n.unop x)) (by
    intro n m θ x
    exact rN_nat θ.unop _ _ (fun t => sg_map θ.unop x t))

lemma io_vertex {n : ℕ} (l : Fin (n+1)) (u : UU) : (io (stdSimplex.vertex l)).f u = l := by
  apply eq_of_forall_ge_iff
  intro j
  rw [io_le]
  have : Su (stdSimplex.vertex (S := ℝ) l) j = if l ≤ j then 1 else 0 := by
    rw [Su]
    simp only [stdSimplex.vertex_coe]
    rw [Finset.sum_pi_single']; simp
  rw [this]
  split_ifs with h
  · simp [h, u.2.2]
  · simp [h, u.2.1]

lemma jj_rr : jj Γ ≫ rr Γ = 𝟙 _ := by
  refine hom_ext' (fun n z => ?_)
  induction n using Opposite.rec with
  | op M =>
  change NS Γ M.len at z
  have h : sg (BT Γ) M ((jj Γ).app (op M) z) = (⟨_, cov.continuous⟩ : C(LL Γ, BB Γ)).comp z.cs := toSing_sg _ _ _ _
  change rN (sg (BT Γ) M ((jj Γ).app (op M) z)) = z
  rw [h]
  refine NS.ext (funext fun k => ?_) (funext fun k => funext fun l => ?_)
  · change z.o ((io (stdSimplex.vertex k)).f u1) = z.o k
    rw [io_vertex]
  · simp only [rN]
    rw [hol_eq _ z.cs (fun a => rfl)]
    change (z.g 0 ((io (stdSimplex.vertex k)).f u1))⁻¹ * (z.g 0 ((io (stdSimplex.vertex l)).f u1)) = _
    rw [io_vertex, io_vertex, z.g_inv, z.mul]

/-- homotopic maps to B give cohomologous cocycles -/
lemma coh_of_homotopic {Z : TopCat.{0}} (φ φ' : Z ⟶ BT Γ) (h : ContinuousMap.Homotopic φ.hom φ'.hom) :
    Coh (TopCat.toSSet.map φ ≫ rr Γ) (TopCat.toSSet.map φ' ≫ rr Γ) := by
  obtain ⟨K⟩ := h
  let Kz : ∀ {n : ℕ} (z : C(Dl n, Z)), C(Dl n × I, BB Γ) := fun z =>
    ⟨fun p => K (p.2, z p.1), K.continuous.comp (continuous_snd.prodMk (z.continuous.comp continuous_fst))⟩
  have h0 : ∀ {n : ℕ} (z : C(Dl n, Z)) t, Kz z (t, 0) = φ (z t) := fun z t => K.map_zero_left _
  have h1 : ∀ {n : ℕ} (z : C(Dl n, Z)) t, Kz z (t, 1) = φ' (z t) := fun z t => K.map_one_left _
  refine ⟨fun z => hol (Kz (sg Z (.mk 0) z)) (stdSimplex.vertex 0, 0) (stdSimplex.vertex 0, 1), fun z => ?_, fun e => ?_⟩
  · have := hol_mem (Kz (sg Z (.mk 0) z)) (stdSimplex.vertex 0, 0) (stdSimplex.vertex 0, 1)
    rw [h0, h1] at this
    exact this
  · have e0 : ∀ s : I, ∀ i : Fin 2, True := fun _ _ => trivial
    have a0 : (((TopCat.toSSet.map φ ≫ rr Γ).app _ e : NS Γ 1)).g 0 1 =
        hol (Kz (sg Z (.mk 1) e)) (stdSimplex.vertex 0, 0) (stdSimplex.vertex 1, 0) := by
      refine Eq.trans ?_ (hol_comp (Kz (sg Z (.mk 1) e)) (⟨fun t => (t, 0), by fun_prop⟩ : C(Dl 1, Dl 1 × I)) (stdSimplex.vertex 0) (stdSimplex.vertex 1))
      change hol (sg (BT Γ) (.mk 1) _) _ _ = _
      congr 1
      ext t; exact (h0 (sg Z (.mk 1) e) t).symm
    have a1 : (((TopCat.toSSet.map φ' ≫ rr Γ).app _ e : NS Γ 1)).g 0 1 =
        hol (Kz (sg Z (.mk 1) e)) (stdSimplex.vertex 0, 1) (stdSimplex.vertex 1, 1) := by
      refine Eq.trans ?_ (hol_comp (Kz (sg Z (.mk 1) e)) (⟨fun t => (t, 1), by fun_prop⟩ : C(Dl 1, Dl 1 × I)) (stdSimplex.vertex 0) (stdSimplex.vertex 1))
      change hol (sg (BT Γ) (.mk 1) _) _ _ = _
      congr 1
      ext t; exact (h1 (sg Z (.mk 1) e) t).symm
    have a2 : ∀ i : Fin 2, hol (Kz (sg Z (.mk 0) ((TopCat.toSSet.obj Z).map (SimplexCategory.δ i).op e))) (stdSimplex.vertex 0, 0) (stdSimplex.vertex 0, 1) =
        hol (Kz (sg Z (.mk 1) e)) (stdSimplex.vertex (i.succAbove 0), 0) (stdSimplex.vertex (i.succAbove 0), 1) := by
      intro i
      have := hol_comp (Kz (sg Z (.mk 1) e)) (⟨fun p => (stdSimplex.map i.succAbove p.1, p.2),
        ((stdSimplex.continuous_map _).comp continuous_fst).prodMk continuous_snd⟩ : C(Dl 0 × I, Dl 1 × I)) (stdSimplex.vertex 0, 0) (stdSimplex.vertex 0, 1)
      simp only [ContinuousMap.coe_mk, stdSimplex.map_vertex] at this
      rw [← this]
      congr 1
    beta_reduce
    rw [a0, a1, a2 0, a2 1]
    exact (hol_mul _ _ _ _).trans (hol_mul _ _ _ _).symm

/-- rectification of continuous maps to the nerve -/
noncomputable def RR (Y : SSet.{0}) (φ : SSet.toTop.obj Y ⟶ SSet.toTop.obj (N Γ)) : Y ⟶ N Γ :=
  sSetTopAdj.unit.app Y ≫ TopCat.toSSet.map (φ ≫ dsc (jj Γ)) ≫ rr Γ

lemma RR_nat {X Y : SSet.{0}} (f : X ⟶ Y) (φ : SSet.toTop.obj Y ⟶ SSet.toTop.obj (N Γ)) :
    RR X (SSet.toTop.map f ≫ φ) = f ≫ RR Y φ := by
  have h := sSetTopAdj.unit.naturality f
  simp only [RR, Functor.map_comp, Category.assoc]
  exact (congrArg (fun k => k ≫ TopCat.toSSet.map φ ≫ TopCat.toSSet.map (dsc (jj Γ)) ≫ rr Γ) h).symm

lemma RR_id : RR (N Γ) (𝟙 _) = 𝟙 _ := by
  have h : sSetTopAdj.unit.app (N Γ) ≫ TopCat.toSSet.map (dsc (jj Γ)) = jj Γ := by
    have := (sSetTopAdj.homEquiv (N Γ) (BT Γ)).apply_symm_apply (jj Γ)
    rw [Adjunction.homEquiv_unit] at this; exact this
  rw [RR, Category.id_comp, ← Category.assoc, h, jj_rr]

lemma RR_map {X : SSet.{0}} (c : X ⟶ N Γ) : RR X (SSet.toTop.map c) = c := by
  have := RR_nat c (𝟙 _)
  rwa [Category.comp_id, RR_id, Category.comp_id] at this

lemma Coh.pre {X Y : SSet.{0}} (f : X ⟶ Y) {c c' : Y ⟶ N Γ} (h : Coh c c') : Coh (f ≫ c) (f ≫ c') := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨fun x => k (f.app _ x), fun x => h1 _, fun e => ?_⟩
  have := h2 (f.app _ e)
  rw [← hom_nat, ← hom_nat] at this
  exact this

lemma RR_coh {Y : SSet.{0}} {φ φ' : SSet.toTop.obj Y ⟶ SSet.toTop.obj (N Γ)} (h : ContinuousMap.Homotopic φ.hom φ'.hom) :
    Coh (RR Y φ) (RR Y φ') := by
  refine Coh.pre _ (coh_of_homotopic _ _ ?_)
  exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX

section faces
variable (X : SSet.{0})
abbrev V0 := X.obj (op (.mk 0))
abbrev E1 := X.obj (op (.mk 1))
abbrev T2 := X.obj (op (.mk 2))
end faces

/-- the vertex map -/
def vx {M : SimplexCategory} (k : Fin (M.len+1)) : SimplexCategory.mk 0 ⟶ M :=
  SimplexCategory.Hom.mk ⟨fun _ => k, fun _ _ _ => le_rfl⟩
def ed {M : SimplexCategory} (k l : Fin (M.len+1)) (h : k ≤ l) : SimplexCategory.mk 1 ⟶ M :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then k else l, by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, if_true, if_false]
    · exact le_rfl
    · exact h
    · subst hj; exact absurd (Fin.le_zero_iff.1 hij) hi
    · exact le_rfl⟩
def tr {M : SimplexCategory} (k l m : Fin (M.len+1)) (h : k ≤ l) (h' : l ≤ m) : SimplexCategory.mk 2 ⟶ M :=
  SimplexCategory.Hom.mk ⟨(![k, l, m] : Fin 3 → Fin (M.len+1)), by
    refine (Fin.monotone_iff_le_succ (n := 2)).2 (fun i => ?_)
    fin_cases i
    · exact h
    · exact h'⟩

lemma scat_ext {M M' : SimplexCategory} {a b : M' ⟶ M} (h : ∀ i, a.toOrderHom i = b.toOrderHom i) : a = b := by
  ext i : 3; exact h i

lemma d1_ed {M : SimplexCategory} (k l : Fin (M.len+1)) (h : k ≤ l) : SimplexCategory.δ 1 ≫ ed k l h = vx k := by
  refine scat_ext (fun i => ?_); fin_cases i; rfl
lemma d0_ed {M : SimplexCategory} (k l : Fin (M.len+1)) (h : k ≤ l) : SimplexCategory.δ 0 ≫ ed k l h = vx l := by
  refine scat_ext (fun i => ?_); fin_cases i; rfl
lemma d2_tr {M : SimplexCategory} (k l m : Fin (M.len+1)) (h : k ≤ l) (h' : l ≤ m) :
    SimplexCategory.δ 2 ≫ tr k l m h h' = ed k l h := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma d0_tr {M : SimplexCategory} (k l m : Fin (M.len+1)) (h : k ≤ l) (h' : l ≤ m) :
    SimplexCategory.δ 0 ≫ tr k l m h h' = ed l m h' := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma d1_tr {M : SimplexCategory} (k l m : Fin (M.len+1)) (h : k ≤ l) (h' : l ≤ m) :
    SimplexCategory.δ 1 ≫ tr k l m h h' = ed k m (h.trans h') := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma vx_comp {M M' : SimplexCategory} (a : M' ⟶ M) (k) : vx k ≫ a = vx (a.toOrderHom k) := rfl
lemma ed_comp {M M' : SimplexCategory} (a : M' ⟶ M) (k l h) : ed k l h ≫ a = ed (a.toOrderHom k) (a.toOrderHom l) (a.toOrderHom.monotone h) := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma ed_id : ed (M := .mk 1) 0 1 (by decide) = 𝟙 _ := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma vx_id : vx (M := .mk 0) 0 = 𝟙 _ := by
  refine scat_ext (fun i => ?_); fin_cases i; rfl

section
variable {X Y : SSet.{0}}
/-- pullback along a simplicial operator -/
def ac {M M' : SimplexCategory} (x : X.obj (op M)) (a : M' ⟶ M) : X.obj (op M') := X.map a.op x
lemma ac_ac {M M' M'' : SimplexCategory} (x : X.obj (op M)) (a : M' ⟶ M) (b : M'' ⟶ M') : ac (ac x a) b = ac x (b ≫ a) := by
  simp only [ac, op_comp, X.map_comp_apply]
lemma ac_id {M : SimplexCategory} (x : X.obj (op M)) : ac x (𝟙 M) = x := by
  simp only [ac, op_id, X.map_id_apply]
lemma ac_hom (f : X ⟶ Y) {M M' : SimplexCategory} (x : X.obj (op M)) (a : M' ⟶ M) : f.app _ (ac x a) = ac (f.app _ x) a :=
  hom_nat f a.op x
abbrev s1 (e : E1 X) : V0 X := ac e (SimplexCategory.δ 1)
abbrev t1 (e : E1 X) : V0 X := ac e (SimplexCategory.δ 0)
end

lemma N_ac {Γ : Gd} {M M' : SimplexCategory} (z : NS Γ M.len) (a : M' ⟶ M) :
    (ac (X := N Γ) z a : NS Γ M'.len) = NS.pull (fun i => a.toOrderHom i) z := rfl

section
variable {X Y : SSet.{0}} {Γ : Gd}

def co (c : X ⟶ N Γ) (x : V0 X) : Γ.Ob := (c.app _ x : NS Γ 0).o 0
def cg (c : X ⟶ N Γ) (e : E1 X) : Γ.G := (c.app _ e : NS Γ 1).g 0 1

lemma co_ac (c : X ⟶ N Γ) {M : SimplexCategory} (x : X.obj (op M)) (k) :
    co c (ac x (vx k)) = (c.app _ x : NS Γ M.len).o k := by
  rw [co, ac_hom]; rfl
lemma cg_ac (c : X ⟶ N Γ) {M : SimplexCategory} (x : X.obj (op M)) (k l h) :
    cg c (ac x (ed k l h)) = (c.app _ x : NS Γ M.len).g k l := by
  rw [cg, ac_hom]; rfl

lemma cg_mem (c : X ⟶ N Γ) (e : E1 X) : Γ.H (co c (s1 e)) (co c (t1 e)) (cg c e) := by
  rw [co, co, ac_hom, ac_hom]
  exact (c.app _ e : NS Γ 1).mem 0 1
lemma cg_mul (c : X ⟶ N Γ) (s : T2 X) :
    cg c (ac s (SimplexCategory.δ 2)) * cg c (ac s (SimplexCategory.δ 0)) = cg c (ac s (SimplexCategory.δ 1)) := by
  rw [cg, cg, cg, ac_hom, ac_hom, ac_hom]
  exact (c.app _ s : NS Γ 2).mul 0 1 2

lemma N_ext {c c' : X ⟶ N Γ} (h0 : ∀ x, co c x = co c' x) (h1 : ∀ e, cg c e = cg c' e) : c = c' := by
  refine hom_ext' (fun n x => ?_)
  induction n using Opposite.rec with
  | op M =>
  have hle : ∀ k l : Fin (M.len+1), k ≤ l → (c.app _ x : NS Γ M.len).g k l = (c'.app _ x : NS Γ M.len).g k l := by
    intro k l h; rw [← cg_ac c x k l h, ← cg_ac c' x k l h, h1]
  refine NS.ext (funext fun k => ?_) (funext fun k => funext fun l => ?_)
  · rw [← co_ac c x k, ← co_ac c' x k, h0]
  · rcases le_total k l with h | h
    · exact hle k l h
    · have hinv : ∀ z : NS Γ M.len, z.g k l = (z.g l k)⁻¹ := fun z => (z.g_inv l k).symm
      exact (hinv _).trans ((congrArg _ (hle l k h)).trans (hinv _).symm)

/-- cocycles give maps to the nerve -/
def cocN (o : V0 X → Γ.Ob) (g : E1 X → Γ.G) (hm : ∀ e, Γ.H (o (s1 e)) (o (t1 e)) (g e))
    (hc : ∀ s : T2 X, g (ac s (SimplexCategory.δ 2)) * g (ac s (SimplexCategory.δ 0)) = g (ac s (SimplexCategory.δ 1))) :
    X ⟶ N Γ :=
  mkHom (fun n x => (⟨fun k => o (ac (M := n.unop) x (vx k)), fun k l => (g (ac (M := n.unop) x (ed 0 k (Fin.zero_le _))))⁻¹ * g (ac (M := n.unop) x (ed 0 l (Fin.zero_le _))),
    fun i j k => by simp [mul_assoc], fun i j => by
      have h1 := hm (ac (M := n.unop) x (ed 0 i (Fin.zero_le _)))
      have h2 := hm (ac (M := n.unop) x (ed 0 j (Fin.zero_le _)))
      simp only [s1, t1, ac_ac, d1_ed, d0_ed] at h1 h2
      exact Γ.mul (Γ.inv h1) h2⟩ : NS Γ n.unop.len)) (by
    intro n m θ x
    change _ = NS.pull (fun i => θ.unop.toOrderHom i) _
    have e : ∀ k, g (ac (M := n.unop) x (ed 0 (θ.unop.toOrderHom 0) (Fin.zero_le _))) *
        g (ac (M := m.unop) (ac (M := n.unop) x θ.unop) (ed 0 k (Fin.zero_le _))) = g (ac (M := n.unop) x (ed 0 (θ.unop.toOrderHom k) (Fin.zero_le _))) := by
      intro k
      have := hc (ac (M := n.unop) x (tr 0 (θ.unop.toOrderHom 0) (θ.unop.toOrderHom k) (Fin.zero_le _) (θ.unop.toOrderHom.monotone (Fin.zero_le _))))
      rw [ac_ac, ac_ac, ac_ac, d2_tr, d0_tr, d1_tr] at this
      rw [ac_ac, ed_comp, this]
    refine NS.ext (funext fun k => ?_) (funext fun k => funext fun l => ?_)
    · change o (ac (M := m.unop) (ac (M := n.unop) x θ.unop) (vx k)) = o (ac (M := n.unop) x (vx (θ.unop.toOrderHom k)))
      rw [ac_ac, vx_comp]
    · change (g (ac (M := m.unop) (ac (M := n.unop) x θ.unop) (ed 0 k (Fin.zero_le _))))⁻¹ * g (ac (M := m.unop) (ac (M := n.unop) x θ.unop) (ed 0 l (Fin.zero_le _))) =
        (g (ac (M := n.unop) x (ed 0 (θ.unop.toOrderHom k) (Fin.zero_le _))))⁻¹ * g (ac (M := n.unop) x (ed 0 (θ.unop.toOrderHom l) (Fin.zero_le _)))
      rw [← e k, ← e l]; simp [mul_assoc])

lemma co_cocN (o : V0 X → Γ.Ob) (g : E1 X → Γ.G) (hm) (hc) (x) : co (cocN o g hm hc) x = o x := by
  change o (ac (M := .mk 0) x (vx 0)) = o x
  rw [vx_id, ac_id]
lemma cg_cocN (o : V0 X → Γ.Ob) (g : E1 X → Γ.G) (hm) (hc) (e) : cg (cocN o g hm hc) e = g e := by
  change (g (ac (M := .mk 1) e (ed 0 0 _)))⁻¹ * g (ac (M := .mk 1) e (ed 0 1 _)) = g e
  have h1 := hc (ac (M := .mk 1) e (tr 0 0 0 le_rfl le_rfl))
  rw [ac_ac, ac_ac, ac_ac, d2_tr, d0_tr, d1_tr] at h1
  rw [ed_id, ac_id, mul_eq_left.1 h1]; simp
end

/-- the presented group -/
def Rls (X : SSet.{0}) : Set (FreeGroup (E1 X)) :=
  {r | ∃ s : T2 X, r = .of (ac s (SimplexCategory.δ 2)) * .of (ac s (SimplexCategory.δ 0)) * (.of (ac s (SimplexCategory.δ 1)))⁻¹}
abbrev GG (X : SSet.{0}) := PresentedGroup (Rls X)
def cl {X : SSet.{0}} (e : E1 X) : GG X := PresentedGroup.of e
lemma cl_mul {X : SSet.{0}} (s : T2 X) :
    cl (ac s (SimplexCategory.δ 2)) * cl (ac s (SimplexCategory.δ 0)) = cl (ac s (SimplexCategory.δ 1)) := by
  have h : (PresentedGroup.mk (Rls X)) (.of (ac s (SimplexCategory.δ 2)) * .of (ac s (SimplexCategory.δ 0)) * (.of (ac s (SimplexCategory.δ 1)))⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨s, rfl⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
  exact h

inductive HH (X : SSet.{0}) : V0 X → V0 X → GG X → Prop
  | edge (e : E1 X) : HH X (s1 e) (t1 e) (cl e)
  | one (x) : HH X x x 1
  | mul {x y z g h} : HH X x y g → HH X y z h → HH X x z (g * h)
  | inv {x y g} : HH X x y g → HH X y x g⁻¹

/-- the fundamental groupoid -/
abbrev PI (X : SSet.{0}) : Gd := ⟨V0 X, GG X, HH X, .one, .mul, .inv⟩

def uu (X : SSet.{0}) : X ⟶ N (PI X) := cocN (Γ := PI X) id cl HH.edge cl_mul

@[simp] lemma co_uu {X : SSet.{0}} (x) : co (uu X) x = x := co_cocN _ _ _ _ _
@[simp] lemma cg_uu {X : SSet.{0}} (e) : cg (uu X) e = cl e := cg_cocN _ _ _ _ _

section
variable {X Y : SSet.{0}} {Γ : Gd}
/-- the homomorphism induced by a cocycle -/
def hh (c : X ⟶ N Γ) : GG X →* Γ.G := PresentedGroup.toGroup (f := cg c) (by
  rintro r ⟨s, rfl⟩
  simp [cg_mul c s])
@[simp] lemma hh_cl (c : X ⟶ N Γ) (e) : hh c (cl e) = cg c e := PresentedGroup.toGroup.of _
lemma hh_mem (c : X ⟶ N Γ) {x y w} (h : HH X x y w) : Γ.H (co c x) (co c y) (hh c w) := by
  induction h with
  | edge e => rw [hh_cl]; exact cg_mem c e
  | one x => rw [map_one]; exact Γ.one _
  | mul _ _ h1 h2 => rw [map_mul]; exact Γ.mul h1 h2
  | inv _ h => rw [map_inv]; exact Γ.inv h
end

/-- maps of nerves induced by functors that come from group homomorphisms -/
def NN {Γ Γ' : Gd} (o : Γ.Ob → Γ'.Ob) (φ : Γ.G →* Γ'.G) (h : ∀ {x y g}, Γ.H x y g → Γ'.H (o x) (o y) (φ g)) : N Γ ⟶ N Γ' :=
  mkHom (fun n (z : NS Γ n.unop.len) => (⟨fun k => o (z.o k), fun k l => φ (z.g k l), fun i j k => by rw [← map_mul, z.mul],
    fun i j => h (z.mem i j)⟩ : NS Γ' n.unop.len)) (fun n m θ x => rfl)

section
variable {X Y : SSet.{0}} {Γ Γ' : Gd}
lemma co_NN (c : X ⟶ N Γ) (o : Γ.Ob → Γ'.Ob) (φ : Γ.G →* Γ'.G) (h) (x) : co (c ≫ NN o φ h) x = o (co c x) := rfl
lemma cg_NN (c : X ⟶ N Γ) (o : Γ.Ob → Γ'.Ob) (φ : Γ.G →* Γ'.G) (h) (e) : cg (c ≫ NN o φ h) e = φ (cg c e) := rfl

/-- extension to the nerve of the fundamental groupoid -/
def hat (c : X ⟶ N Γ) : N (PI X) ⟶ N Γ := NN (Γ := PI X) (co c) (hh c) (hh_mem c)

lemma uu_hat (c : X ⟶ N Γ) : uu X ≫ hat c = c := by
  refine N_ext (fun x => ?_) (fun e => ?_)
  · exact congrArg (co c) (co_uu x)
  · exact (congrArg (hh c) (cg_uu e)).trans (hh_cl c e)

/-- functoriality of the fundamental groupoid -/
def pf (f : X ⟶ Y) : GG X →* GG Y := hh (Γ := PI Y) (f ≫ uu Y)
lemma pf_cl (f : X ⟶ Y) (e : E1 X) : pf f (cl e) = cl (f.app _ e) := by
  rw [pf]; refine (hh_cl _ _).trans ?_
  exact cg_uu (f.app _ e)
lemma pf_mem (f : X ⟶ Y) {x y w} (h : HH X x y w) : HH Y (f.app _ x) (f.app _ y) (pf f w) := by
  have := hh_mem (Γ := PI Y) (f ≫ uu Y) h
  have e : ∀ x, co (f ≫ uu Y) x = f.app _ x := fun x => co_uu (f.app _ x)
  rw [e, e] at this; exact this
lemma pf_comp {Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (w) : pf (f ≫ g) w = pf g (pf f w) := by
  have : pf (f ≫ g) = (pf g).comp (pf f) := by
    refine PresentedGroup.ext (fun e => ?_)
    change pf (f ≫ g) (cl e) = pf g (pf f (cl e))
    rw [pf_cl, pf_cl, pf_cl]; rfl
  rw [this]; rfl
lemma pf_id (w) : pf (𝟙 X) w = w := by
  have : pf (𝟙 X) = MonoidHom.id _ := by
    refine PresentedGroup.ext (fun e => ?_)
    change pf (𝟙 X) (cl e) = cl e
    rw [pf_cl]; rfl
  rw [this]; rfl
end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

def hset (A B : TopCat.{0}) : Setoid C(A, B) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- spaces up to homotopy -/
structure HT where
  T : TopCat.{0}
instance : Category HT where
  Hom A B := Quotient (hset A.T B.T)
  id A := Quotient.mk _ (ContinuousMap.id _)
  comp f g := Quotient.map₂ (fun f g => ContinuousMap.comp g f) (fun _ _ h _ _ h' => ContinuousMap.Homotopic.comp h' h) f g
  id_comp := by rintro _ _ ⟨f⟩; rfl
  comp_id := by rintro _ _ ⟨f⟩; rfl
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; rfl

def hT : SSet.{0} ⥤ HT where
  obj X := ⟨SSet.toTop.obj X⟩
  map f := Quotient.mk _ (SSet.toTop.map f).hom
  map_id X := by rw [SSet.toTop.map_id]; rfl
  map_comp f g := by rw [SSet.toTop.map_comp]; rfl

lemma hT_eq {X Y : SSet.{0}} {f g : X ⟶ Y} : hT.map f = hT.map g ↔ ContinuousMap.Homotopic (SSet.toTop.map f).hom (SSet.toTop.map g).hom :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- weak equivalences -/
def WE {X Y : SSet.{0}} (i : X ⟶ Y) : Prop :=
  ∃ g : C(SSet.toTop.obj Y, SSet.toTop.obj X),
    ContinuousMap.Homotopic (g.comp (SSet.toTop.map i).hom) (ContinuousMap.id _) ∧ ContinuousMap.Homotopic ((SSet.toTop.map i).hom.comp g) (ContinuousMap.id _)

lemma we_iff {X Y : SSet.{0}} (f : X ⟶ Y) : WE f ↔ IsIso (hT.map f) := by
  constructor
  · rintro ⟨g, h1, h2⟩
    exact ⟨Quotient.mk _ g, Quotient.sound h1, Quotient.sound h2⟩
  · rintro ⟨g, h1, h2⟩
    induction g using Quotient.ind with
    | _ g => exact ⟨g, Quotient.exact h1, Quotient.exact h2⟩

lemma we_of_inv {X Y : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ X) (h : hT.map (f ≫ g) = hT.map (𝟙 X)) (h' : hT.map (g ≫ f) = hT.map (𝟙 Y)) : WE f := by
  rw [we_iff]
  exact ⟨hT.map g, by rw [← hT.map_comp, h, hT.map_id], by rw [← hT.map_comp, h', hT.map_id]⟩
lemma WE.comp {X Y Z : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : WE f) (hg : WE g) : WE (f ≫ g) := by
  rw [we_iff] at *; rw [hT.map_comp]; infer_instance
lemma WE.of_left {X Y Z : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : WE f) (hg : WE (f ≫ g)) : WE g := by
  rw [we_iff] at *; rw [hT.map_comp] at hg; exact IsIso.of_isIso_comp_left (hT.map f) _
lemma WE.of_right {X Y Z : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : WE g) (hf : WE (f ≫ g)) : WE f := by
  rw [we_iff] at *; rw [hT.map_comp] at hf; exact IsIso.of_isIso_comp_right _ (hT.map g)
lemma WE.congr {X Y : SSet.{0}} {f g : X ⟶ Y} (hf : WE f) (h : hT.map f = hT.map g) : WE g := by
  rw [we_iff] at *; rw [← h]; exact hf

lemma SH.hT {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SH f g) : hT.map f = hT.map g := hT_eq.2 H.homotopic

section
variable {X Y : SSet.{0}} {Γ : Gd}

lemma coh_iff {c c' : X ⟶ N Γ} : Coh c c' ↔ ∃ k : V0 X → Γ.G, (∀ x, Γ.H (co c x) (co c' x) (k x)) ∧
    ∀ e, cg c e * k (t1 e) = k (s1 e) * cg c' e := Iff.rfl

lemma coh_word {c c' : X ⟶ N Γ} {k : V0 X → Γ.G} (hk : ∀ e, cg c e * k (t1 e) = k (s1 e) * cg c' e) {x y w} (h : HH X x y w) :
    hh c w * k y = k x * hh c' w := by
  induction h with
  | edge e => rw [hh_cl, hh_cl]; exact hk e
  | one x => simp
  | mul _ _ h1 h2 => rw [map_mul, map_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | inv _ h =>
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc]; simp

open Classical in
lemma Coh.hT {c c' : X ⟶ N Γ} (h : Coh c c') : hT.map c = hT.map c' := by
  obtain ⟨k, hk, he⟩ := coh_iff.1 h
  have hm : ∀ (M : SimplexCategory) (x : X.obj (op M)) (χ : Fin (M.len+1) →o Fin 2) (i),
      Γ.H ((c.app _ x : NS Γ M.len).o i) (if χ i = 0 then (c.app _ x : NS Γ M.len).o i else (c'.app _ x : NS Γ M.len).o i)
        (if χ i = 0 then 1 else k (ac x (vx i))) := by
    intro M x χ i
    split
    · exact Γ.one _
    · have := hk (ac x (vx i)); rw [co_ac, co_ac] at this; exact this
  refine SH.hT ⟨fun M x χ => (⟨fun i => if χ i = 0 then (c.app _ x : NS Γ M.len).o i else (c'.app _ x : NS Γ M.len).o i,
    fun i j => (if χ i = 0 then 1 else k (ac x (vx i)))⁻¹ * (c.app _ x : NS Γ M.len).g i j * (if χ j = 0 then 1 else k (ac x (vx j))),
    fun i j l => ?_, fun i j => Γ.mul (Γ.mul (Γ.inv (hm M x χ i)) ((c.app _ x : NS Γ M.len).mem i j)) (hm M x χ j)⟩ : NS Γ M.len), ?_, ?_, ?_⟩
  · rw [← (c.app _ x : NS Γ M.len).mul i j l]; group
  · intro M M' a x χ
    have e1 : (c.app _ (X.map a.op x) : NS Γ M'.len) = NS.pull (fun i => a.toOrderHom i) (c.app _ x : NS Γ M.len) := hom_nat c a.op x
    have e2 : (c'.app _ (X.map a.op x) : NS Γ M'.len) = NS.pull (fun i => a.toOrderHom i) (c'.app _ x : NS Γ M.len) := hom_nat c' a.op x
    have e3 : ∀ i, ac (X.map a.op x) (vx i) = ac x (vx (a.toOrderHom i)) := fun i => by
      rw [← vx_comp]; exact ac_ac x a _
    refine NS.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change (if χ (a.toOrderHom i) = 0 then (c.app _ (X.map a.op x) : NS Γ M'.len).o i else (c'.app _ (X.map a.op x) : NS Γ M'.len).o i) = _
      rw [e1, e2]; rfl
    · change (if χ (a.toOrderHom i) = 0 then 1 else k (ac (X.map a.op x) (vx i)))⁻¹ * (c.app _ (X.map a.op x) : NS Γ M'.len).g i j * (if χ (a.toOrderHom j) = 0 then 1 else k (ac (X.map a.op x) (vx j))) = _
      rw [e1, e3, e3]; rfl
  · intro M x
    refine NS.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change (if (0 : Fin 2) = 0 then (c.app _ x : NS Γ M.len).o i else (c'.app _ x : NS Γ M.len).o i) = _
      rw [if_pos rfl]
    · change (if (0 : Fin 2) = 0 then 1 else k (ac x (vx i)))⁻¹ * (c.app _ x : NS Γ M.len).g i j * (if (0 : Fin 2) = 0 then 1 else k (ac x (vx j))) = _
      simp
  · intro M x
    refine NS.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change (if (1 : Fin 2) = 0 then (c.app _ x : NS Γ M.len).o i else (c'.app _ x : NS Γ M.len).o i) = _
      rw [if_neg (by decide)]
    · change (if (1 : Fin 2) = 0 then 1 else k (ac x (vx i)))⁻¹ * (c.app _ x : NS Γ M.len).g i j * (if (1 : Fin 2) = 0 then 1 else k (ac x (vx j))) = (c'.app _ x : NS Γ M.len).g i j
      have key : ∀ i j, i ≤ j → (c.app _ x : NS Γ M.len).g i j * k (ac x (vx j)) = k (ac x (vx i)) * (c'.app _ x : NS Γ M.len).g i j := by
        intro i j hij
        have := he (ac x (ed i j hij))
        rw [cg_ac, cg_ac, t1, s1, ac_ac, ac_ac, d1_ed, d0_ed] at this
        exact this
      rw [if_neg (by decide), if_neg (by decide), mul_assoc, inv_mul_eq_iff_eq_mul]
      rcases le_total i j with hij | hij
      · exact key i j hij
      · have h1 := key j i hij
        have h2 := (c.app _ x : NS Γ M.len).g_inv j i
        have h3 := (c'.app _ x : NS Γ M.len).g_inv j i
        rw [← h2, ← h3, inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, mul_inv_cancel, mul_one]

lemma coh_of_hT {c c' : X ⟶ N Γ} (h : OMAX.hT.map c = OMAX.hT.map c') : Coh c c' := by
  have := RR_coh (hT_eq.1 h)
  rwa [RR_map, RR_map] at this

lemma WE.inj {f : X ⟶ Y} (hf : WE f) {c c' : Y ⟶ N Γ} (h : Coh (f ≫ c) (f ≫ c')) : Coh c c' := by
  have := h.hT
  rw [OMAX.hT.map_comp, OMAX.hT.map_comp] at this
  have : IsIso (OMAX.hT.map f) := (we_iff f).1 hf
  exact coh_of_hT ((cancel_epi (OMAX.hT.map f)).1 ‹_›)

lemma WE.ext {f : X ⟶ Y} (hf : WE f) (c : X ⟶ N Γ) : ∃ c' : Y ⟶ N Γ, Coh (f ≫ c') c := by
  obtain ⟨g, h1, h2⟩ := hf
  refine ⟨RR Y (TopCat.ofHom g ≫ SSet.toTop.map c), ?_⟩
  rw [← RR_nat]
  conv => arg 2; rw [← RR_map c]
  refine RR_coh ?_
  exact (ContinuousMap.Homotopic.refl (SSet.toTop.map c).hom).comp h1

/-- the induced map of nerves -/
def Np (f : X ⟶ Y) : N (PI X) ⟶ N (PI Y) := NN (Γ := PI X) (Γ' := PI Y) (fun x => f.app _ x) (pf f) (pf_mem f)

lemma uu_Np (f : X ⟶ Y) : uu X ≫ Np f = f ≫ uu Y := by
  refine N_ext (fun x => ?_) (fun e => ?_)
  · exact (congrArg (fun x => f.app _ x) (co_uu x)).trans (co_uu (f.app _ x)).symm
  · exact ((congrArg (pf f) (cg_uu e)).trans (pf_cl f e)).trans (cg_uu (f.app _ e)).symm

lemma hh_uu (w : GG X) : hh (Γ := PI X) (uu X) w = w := by
  have : hh (Γ := PI X) (uu X) = MonoidHom.id _ := by
    refine PresentedGroup.ext (fun e => ?_)
    exact (hh_cl _ _).trans (cg_uu e)
  rw [this]; rfl
lemma hh_comp (f : X ⟶ Y) (c : Y ⟶ N Γ) (w) : hh (f ≫ c) w = hh c (pf f w) := by
  have : hh (f ≫ c) = (hh c).comp (pf f) := by
    refine PresentedGroup.ext (fun e => ?_)
    refine (hh_cl _ _).trans ?_
    change _ = hh c (pf f (cl e))
    rw [pf_cl, hh_cl]; rfl
  rw [this]; rfl
lemma hh_NN {Γ' : Gd} (c : X ⟶ N Γ) (o : Γ.Ob → Γ'.Ob) (φ : Γ.G →* Γ'.G) (h) (w) : hh (c ≫ NN o φ h) w = φ (hh c w) := by
  have : hh (c ≫ NN o φ h) = φ.comp (hh c) := by
    refine PresentedGroup.ext (fun e => ?_)
    refine (hh_cl _ _).trans ?_
    change _ = φ (hh c (cl e))
    rw [hh_cl]; rfl
  rw [this]; rfl

/-- maps into the nerve of the fundamental groupoid -/
def hp (r : Y ⟶ N (PI X)) : GG Y →* GG X := hh (Γ := PI X) r
lemma hp_mem (r : Y ⟶ N (PI X)) {x y w} (h : HH Y x y w) : HH X (co r x) (co r y) (hp r w) := hh_mem (Γ := PI X) r h

/-- weak equivalences induce equivalences of fundamental groupoids -/
lemma WE.pi {f : X ⟶ Y} (hf : WE f) : ∃ (r : Y ⟶ N (PI X)) (k : V0 X → GG X) (l : V0 Y → GG Y),
    (∀ x : V0 X, HH X (co r (f.app _ x)) x (k x)) ∧ (∀ x y w, HH X x y w → hp r (pf f w) * k y = k x * w) ∧
    (∀ y, HH Y (f.app _ (co r y)) y (l y)) ∧ (∀ x y w, HH Y x y w → pf f (hp r w) * l y = l x * w) := by
  obtain ⟨r, hr⟩ := hf.ext (uu X)
  have h2 : Coh (r ≫ Np f) (uu Y) := by
    refine hf.inj ?_
    rw [← uu_Np]
    refine coh_of_hT ?_
    have := hr.hT
    rw [← Category.assoc, OMAX.hT.map_comp, this, ← OMAX.hT.map_comp]
  obtain ⟨k, hk, he⟩ := coh_iff.1 hr
  obtain ⟨l, hl, he'⟩ := coh_iff.1 h2
  refine ⟨r, k, l, fun x => ?_, fun x y w h => ?_, fun y => ?_, fun x y w h => ?_⟩
  · have := hk x; rw [co_uu] at this; exact this
  · have := coh_word he h
    rw [hh_comp, hh_uu] at this; exact this
  · have := hl y; rw [co_uu] at this; exact this
  · have := coh_word he' h
    rw [hh_uu] at this
    exact (congrArg (· * l y) (hh_NN (Γ' := PI Y) r _ _ _ w).symm).trans this

lemma WE.faith {f : X ⟶ Y} (hf : WE f) {x y w w'} (h : HH X x y w) (h' : HH X x y w') (e : pf f w = pf f w') : w = w' := by
  obtain ⟨r, k, l, h1, h2, h3, h4⟩ := hf.pi
  have := (h2 _ _ _ h).symm.trans ((by rw [e] : _ = _).trans (h2 _ _ _ h'))
  exact mul_left_cancel this
lemma WE.ess {f : X ⟶ Y} (hf : WE f) (y) : ∃ x w, HH Y (f.app _ x) y w := by
  obtain ⟨r, k, l, h1, h2, h3, h4⟩ := hf.pi
  exact ⟨_, _, h3 y⟩
lemma WE.full {f : X ⟶ Y} (hf : WE f) {x y w} (h : HH Y (f.app _ x) (f.app _ y) w) : ∃ v, HH X x y v ∧ pf f v = w := by
  obtain ⟨r, k, l, h1, h2, h3, h4⟩ := hf.pi
  have hv : HH X x y ((k x)⁻¹ * hp r w * k y) := .mul (.mul (.inv (h1 x)) (hp_mem r h)) (h1 y)
  refine ⟨_, hv, ?_⟩
  have e := h2 _ _ _ hv
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at e
  have e := mul_right_cancel e
  have a1 := h4 _ _ _ h
  have a2 := h4 _ _ _ (pf_mem f hv)
  rw [e] at a2
  exact mul_left_cancel (a2.symm.trans a1)

/-- one-truncated -/
def Q (X : SSet.{0}) : Prop := WE (uu X)

lemma WE.Np {f : X ⟶ Y} (hf : WE f) : WE (Np f) := by
  obtain ⟨r, k, l, h1, h2, h3, h4⟩ := hf.pi
  refine we_of_inv _ (hat r) (Coh.hT (coh_iff.2 ⟨fun z => k (co (𝟙 (N (PI X))) z), fun z => h1 _, fun e => ?_⟩))
    (Coh.hT (coh_iff.2 ⟨fun z => l (co (𝟙 (N (PI Y))) z), fun z => h3 _, fun e => ?_⟩))
  · exact h2 _ _ _ ((e : NS (PI X) 1).mem 0 1)
  · exact h4 _ _ _ ((e : NS (PI Y) 1).mem 0 1)

lemma WE.Q {f : X ⟶ Y} (hf : WE f) : Q X ↔ Q Y := by
  constructor
  · intro h
    have := h.comp hf.Np
    rw [uu_Np] at this
    exact hf.of_left this
  · intro h
    have := hf.comp h
    rw [← uu_Np] at this
    exact hf.Np.of_right this
end

section
variable {Γ : Gd}
def edN {a b : Γ.Ob} {g : Γ.G} (h : Γ.H a b g) : E1 (N Γ) :=
  (⟨![a, b], fun i j => (![1, g] i)⁻¹ * ![1, g] j, fun i j k => by group, fun i j => by
    fin_cases i <;> fin_cases j
    · simpa using Γ.one a
    · simpa using h
    · simpa using Γ.inv h
    · simpa using Γ.one b⟩ : NS Γ 1)
def trN {a b c : Γ.Ob} {g h : Γ.G} (h1 : Γ.H a b g) (h2 : Γ.H b c h) : T2 (N Γ) :=
  (⟨![a, b, c], fun i j => (![1, g, g*h] i)⁻¹ * ![1, g, g*h] j, fun i j k => by group, fun i j => by
    fin_cases i <;> fin_cases j
    · simpa using Γ.one a
    · simpa using h1
    · simpa using Γ.mul h1 h2
    · simpa using Γ.inv h1
    · simpa using Γ.one b
    · simpa using h2
    · simpa using Γ.inv (Γ.mul h1 h2)
    · simpa using Γ.inv h2
    · simpa using Γ.one c⟩ : NS Γ 2)

lemma NS1_ext {z z' : NS Γ 1} (h0 : z.o 0 = z'.o 0) (h1 : z.o 1 = z'.o 1) (h : z.g 0 1 = z'.g 0 1) : z = z' := by
  refine NS.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · fin_cases i
    · exact h0
    · exact h1
  · fin_cases i <;> fin_cases j
    · exact (z.g_self 0).trans (z'.g_self 0).symm
    · exact h
    · exact (z.g_inv 0 1).symm.trans ((congrArg _ h).trans (z'.g_inv 0 1))
    · exact (z.g_self 1).trans (z'.g_self 1).symm
lemma NS0_ext {z z' : NS Γ 0} (h0 : z.o 0 = z'.o 0) : z = z' := by
  refine NS.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · fin_cases i; exact h0
  · fin_cases i; fin_cases j; exact (z.g_self 0).trans (z'.g_self 0).symm

lemma cl_tri (z1 z2 z3 : NS Γ 1) (h1 : z1.o 0 = z3.o 0) (h2 : z1.o 1 = z2.o 0) (h3 : z2.o 1 = z3.o 1) (h : z1.g 0 1 * z2.g 0 1 = z3.g 0 1) :
    cl (X := N Γ) z1 * cl (X := N Γ) z2 = cl (X := N Γ) z3 := by
  have m1 := z1.mem 0 1
  have m2 := z2.mem 0 1
  rw [← h2] at m2
  have := cl_mul (trN m1 m2)
  have e1 : z1 = (ac (trN m1 m2) (SimplexCategory.δ 2) : NS Γ 1) := NS1_ext rfl rfl (by
    change _ = (1 : Γ.G)⁻¹ * z1.g 0 1
    simp)
  have e2 : z2 = (ac (trN m1 m2) (SimplexCategory.δ 0) : NS Γ 1) := NS1_ext h2.symm rfl (by
    change _ = (z1.g 0 1)⁻¹ * (z1.g 0 1 * z2.g 0 1)
    simp)
  have e3 : z3 = (ac (trN m1 m2) (SimplexCategory.δ 1) : NS Γ 1) := NS1_ext h1.symm h3.symm (by
    change _ = (1 : Γ.G)⁻¹ * (z1.g 0 1 * z2.g 0 1)
    rw [h]; simp)
  exact (congrArg₂ (· * ·) (congrArg (cl (X := N Γ)) e1) (congrArg (cl (X := N Γ)) e2)).trans (this.trans (congrArg (cl (X := N Γ)) e3).symm)

lemma cl_N {x y w} (h : HH (N Γ) x y w) : ∀ z : NS Γ 1, z.o 0 = co (𝟙 (N Γ)) x → z.o 1 = co (𝟙 (N Γ)) y → z.g 0 1 = hh (𝟙 (N Γ)) w → cl (X := N Γ) z = w := by
  induction h with
  | edge e =>
    intro z h0 h1 h
    rw [hh_cl] at h
    rw [show z = (e : NS Γ 1) from NS1_ext h0 h1 h]
  | one x =>
    intro z h0 h1 h
    rw [map_one] at h
    have := cl_tri z z z rfl (h1.trans h0.symm) rfl (by rw [h, one_mul])
    exact mul_eq_left.1 this
  | mul a b ha hb =>
    intro z h0 h1 h
    have ma := hh_mem (𝟙 (N Γ)) a
    have mb := hh_mem (𝟙 (N Γ)) b
    rw [← ha (edN ma) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; simp), ← hb (edN mb) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; simp)]
    refine (cl_tri _ _ _ h0.symm rfl h1.symm ?_).symm
    rw [h, map_mul]
    change ((1 : Γ.G)⁻¹ * _) * ((1 : Γ.G)⁻¹ * _) = _; simp
  | @inv x y g a ha =>
    intro z h0 h1 h
    have ma := hh_mem (𝟙 (N Γ)) a
    have e := ha (edN ma) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; simp)
    rw [map_inv] at h
    have i1 := cl_tri (edN ma) z (edN (Γ.one (co (𝟙 (N Γ)) x))) rfl h0.symm h1 (by rw [h]; change ((1 : Γ.G)⁻¹ * _) * _ = (1 : Γ.G)⁻¹ * 1; simp)
    have i2 := cl_tri (edN (Γ.one (co (𝟙 (N Γ)) x))) (edN (Γ.one (co (𝟙 (N Γ)) x))) (edN (Γ.one (co (𝟙 (N Γ)) x))) rfl rfl rfl (by change ((1 : Γ.G)⁻¹ * 1) * ((1 : Γ.G)⁻¹ * 1) = (1 : Γ.G)⁻¹ * 1; simp)
    rw [mul_eq_left.1 i2, e] at i1
    exact (inv_eq_of_mul_eq_one_right i1).symm

lemma Q_N : Q (N Γ) := by
  have h : hat (𝟙 (N Γ)) ≫ uu (N Γ) = 𝟙 _ := by
    refine N_ext (fun x => ?_) (fun e => ?_)
    · refine (co_uu ((hat (𝟙 (N Γ))).app _ x)).trans ?_
      exact NS0_ext rfl
    · refine (cg_uu ((hat (𝟙 (N Γ))).app _ e)).trans ?_
      exact cl_N ((e : NS (PI (N Γ)) 1).mem 0 1) _ rfl rfl rfl
  exact we_of_inv _ (hat (𝟙 _)) (by rw [uu_hat]) (by rw [h])
end

end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

/-- the constant map -/
def cst (M : SimplexCategory) : M ⟶ .mk 0 := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
lemma to_zero {M : SimplexCategory} (a b : M ⟶ .mk 0) : a = b :=
  scat_ext (fun _ => Subsingleton.elim (α := Fin 1) _ _)

section
variable {X Y : SSet.{0}}
/-- degenerate simplices -/
def dg (d : V0 X) (M : SimplexCategory) : X.obj (op M) := ac d (cst M)
lemma ac_dg (d : V0 X) {M M' : SimplexCategory} (a : M' ⟶ M) : ac (dg d M) a = dg d M' := by
  rw [dg, ac_ac, dg, to_zero (a ≫ cst M) (cst M')]
lemma dg_zero (d : V0 X) : dg d (.mk 0) = d := by
  rw [dg, to_zero (cst (.mk 0)) (𝟙 _), ac_id]
lemma dg_hom (f : X ⟶ Y) (d : V0 X) (M) : f.app _ (dg d M) = dg (f.app _ d) M := ac_hom f d _
end

/-- simplicial categories, elementwise -/
structure SC where
  Ob : Type
  H : Ob → Ob → SSet.{0}
  c : ∀ {x y z : Ob} {M : SimplexCategory}, (H x y).obj (op M) → (H y z).obj (op M) → (H x z).obj (op M)
  e : ∀ (x : Ob) (M : SimplexCategory), (H x x).obj (op M)
  ac_c : ∀ {x y z : Ob} {M M' : SimplexCategory} (f : (H x y).obj (op M)) (g : (H y z).obj (op M)) (a : M' ⟶ M),
    ac (c f g) a = c (ac f a) (ac g a)
  ac_e : ∀ (x : Ob) {M M' : SimplexCategory} (a : M' ⟶ M), ac (e x M) a = e x M'
  ec : ∀ {x y : Ob} {M : SimplexCategory} (f : (H x y).obj (op M)), c (e x M) f = f
  ce : ∀ {x y : Ob} {M : SimplexCategory} (f : (H x y).obj (op M)), c f (e y M) = f
  assoc : ∀ {x y z w : Ob} {M : SimplexCategory} (f : (H x y).obj (op M)) (g : (H y z).obj (op M)) (h : (H z w).obj (op M)),
    c (c f g) h = c f (c g h)

namespace SC
variable (D : SC)

instance cat : Category D.Ob where
  Hom x y := V0 (D.H x y)
  id x := D.e x _
  comp f g := D.c f g
  id_comp f := D.ec f
  comp_id f := D.ce f
  assoc f g h := D.assoc f g h

variable {D}
lemma dg_c {x y z : D.Ob} (f : V0 (D.H x y)) (g : V0 (D.H y z)) (M) : dg (D.c f g) M = D.c (dg f M) (dg g M) := D.ac_c _ _ _
lemma dg_e (x : D.Ob) (M) : dg (D.e x (.mk 0)) M = D.e x M := D.ac_e _ _

/-- whiskering -/
def lam {w x : D.Ob} (d : V0 (D.H w x)) (y : D.Ob) : D.H x y ⟶ D.H w y :=
  mkHom (fun n f => D.c (M := n.unop) (dg d n.unop) f) (fun n m θ f => by
    refine Eq.trans ?_ (D.ac_c (M := n.unop) (M' := m.unop) (dg d n.unop) f θ.unop).symm
    rw [ac_dg]; rfl)
def rho {y z : D.Ob} (x : D.Ob) (g : V0 (D.H y z)) : D.H x y ⟶ D.H x z :=
  mkHom (fun n f => D.c (M := n.unop) f (dg g n.unop)) (fun n m θ f => by
    refine Eq.trans ?_ (D.ac_c (M := n.unop) (M' := m.unop) f (dg g n.unop) θ.unop).symm
    rw [ac_dg]; rfl)
lemma lam_app {w x y : D.Ob} (d : V0 (D.H w x)) {M} (f : (D.H x y).obj (op M)) : (lam d y).app _ f = D.c (dg d M) f := rfl
lemma rho_app {x y z : D.Ob} (g : V0 (D.H y z)) {M} (f : (D.H x y).obj (op M)) : (rho x g).app _ f = D.c f (dg g M) := rfl
lemma lam_zero {w x y : D.Ob} (d : V0 (D.H w x)) (f : V0 (D.H x y)) : (lam d y).app _ f = D.c d f := by
  rw [lam_app, dg_zero]
lemma rho_zero {x y z : D.Ob} (g : V0 (D.H y z)) (f : V0 (D.H x y)) : (rho x g).app _ f = D.c f g := by
  rw [rho_app, dg_zero]
lemma lam_e (x y : D.Ob) : lam (D.e x _) y = 𝟙 (D.H x y) := by
  refine hom_ext' (fun n f => ?_)
  change D.c (M := n.unop) (dg (D.e x _) n.unop) f = f
  rw [dg_e, D.ec]
lemma rho_e (x y : D.Ob) : rho x (D.e y _) = 𝟙 (D.H x y) := by
  refine hom_ext' (fun n f => ?_)
  change D.c (M := n.unop) f (dg (D.e y _) n.unop) = f
  rw [dg_e, D.ce]
lemma lam_c {w w' x : D.Ob} (f : V0 (D.H w w')) (g : V0 (D.H w' x)) (y : D.Ob) : lam (D.c f g) y = lam g y ≫ lam f y := by
  refine hom_ext' (fun n h => ?_)
  change D.c (M := n.unop) (dg (D.c f g) n.unop) h = D.c (dg f n.unop) (D.c (dg g n.unop) h)
  rw [dg_c, D.assoc]
lemma rho_c {y z z' : D.Ob} (x : D.Ob) (f : V0 (D.H y z)) (g : V0 (D.H z z')) : rho x (D.c f g) = rho x f ≫ rho x g := by
  refine hom_ext' (fun n h => ?_)
  change D.c (M := n.unop) h (dg (D.c f g) n.unop) = D.c (D.c h (dg f n.unop)) (dg g n.unop)
  rw [dg_c, D.assoc]
lemma lam_rho {w x y z : D.Ob} (f : V0 (D.H w x)) (g : V0 (D.H y z)) : lam f y ≫ rho w g = rho x g ≫ lam f z := by
  refine hom_ext' (fun n h => ?_)
  exact D.assoc (M := n.unop) (dg f n.unop) h (dg g n.unop)
end SC

lemma HH.nat {X : SSet.{0}} {G : Type} [Group G] (F F' : GG X →* G) (A : V0 X → G)
    (h : ∀ e : E1 X, F (cl e) * A (t1 e) = A (s1 e) * F' (cl e)) {x y w} (hw : HH X x y w) : F w * A y = A x * F' w := by
  induction hw with
  | edge e => exact h e
  | one x => simp
  | mul _ _ h1 h2 => rw [map_mul, map_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  | inv _ h =>
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc]; simp

lemma ed_const {M : SimplexCategory} (k : Fin (M.len+1)) : ed k k le_rfl = cst _ ≫ vx k := by
  refine scat_ext (fun i => ?_); fin_cases i <;> rfl
lemma vx0 : vx (M := .mk 1) 0 = SimplexCategory.δ 1 := by
  refine scat_ext (fun i => ?_); fin_cases i; rfl
lemma vx1 : vx (M := .mk 1) 1 = SimplexCategory.δ 0 := by
  refine scat_ext (fun i => ?_); fin_cases i; rfl

namespace SC
variable {D : SC}
lemma exch1 {x y z : D.Ob} (a : E1 (D.H x y)) (b : E1 (D.H y z)) :
    cl (D.c a (dg (s1 b) _)) * cl (D.c (dg (t1 a) _) b) = cl (D.c a b) := by
  have := cl_mul (D.c (ac a (tr (M := .mk 1) 0 1 1 (by decide) (by decide))) (ac b (tr (M := .mk 1) 0 0 1 (by decide) (by decide))))
  rw [D.ac_c, D.ac_c, D.ac_c] at this
  simp only [ac_ac, d2_tr, d0_tr, d1_tr] at this
  rw [ed_id, ac_id, ac_id, ed_const, ed_const, ← ac_ac, ← ac_ac, vx0, vx1] at this
  exact this
lemma exch2 {x y z : D.Ob} (a : E1 (D.H x y)) (b : E1 (D.H y z)) :
    cl (D.c (dg (s1 a) _) b) * cl (D.c a (dg (t1 b) _)) = cl (D.c a b) := by
  have := cl_mul (D.c (ac a (tr (M := .mk 1) 0 0 1 (by decide) (by decide))) (ac b (tr (M := .mk 1) 0 1 1 (by decide) (by decide))))
  rw [D.ac_c, D.ac_c, D.ac_c] at this
  simp only [ac_ac, d2_tr, d0_tr, d1_tr] at this
  rw [ed_id, ac_id, ac_id, ed_const, ed_const, ← ac_ac, ← ac_ac, vx0, vx1] at this
  exact this

lemma exch {x y z : D.Ob} {a a' : V0 (D.H x y)} {b b' : V0 (D.H y z)} {w v} (ha : HH _ a a' w) (hb : HH _ b b' v) :
    pf (rho x b) w * pf (lam a' z) v = pf (lam a z) v * pf (rho x b') w := by
  refine HH.nat (pf (rho x b)) (pf (rho x b')) (fun a => pf (lam a z) v) (fun e => ?_) ha
  refine (HH.nat (pf (lam (s1 e) z)) (pf (lam (t1 e) z)) (fun b => pf (rho x b) (cl e)) (fun e' => ?_) hb).symm
  rw [pf_cl, pf_cl, pf_cl, pf_cl]
  exact (exch2 e e').trans (exch1 e e').symm
end SC

/-- untyped 2-cells -/
structure Ce (X : SSet.{0}) where
  s : V0 X
  t : V0 X
  w : GG X
  h : HH X s t w
lemma Ce.ext {X : SSet.{0}} {a b : Ce X} (h1 : a.s = b.s) (h2 : a.t = b.t) (h3 : a.w = b.w) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl
namespace Ce
variable {X Y Z : SSet.{0}}
open Classical in
def v (a b : Ce X) : Ce X := if h : a.t = b.s then ⟨a.s, b.t, a.w * b.w, .mul a.h (by rw [h]; exact b.h)⟩ else a
lemma v_eq {a b : Ce X} (h : a.t = b.s) : v a b = ⟨a.s, b.t, a.w * b.w, .mul a.h (by rw [h]; exact b.h)⟩ := dif_pos h
def map (f : X ⟶ Y) (a : Ce X) : Ce Y := ⟨f.app _ a.s, f.app _ a.t, pf f a.w, pf_mem f a.h⟩
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : Ce X) : map (f ≫ g) a = map g (map f a) := by
  refine Ce.ext rfl rfl ?_
  exact pf_comp f g a.w
lemma map_id (a : Ce X) : map (𝟙 X) a = a := Ce.ext rfl rfl (pf_id a.w)
lemma map_v (f : X ⟶ Y) {a b : Ce X} (h : a.t = b.s) : map f (v a b) = v (map f a) (map f b) := by
  rw [v_eq h, v_eq (congrArg (fun x => f.app _ x) h)]
  exact Ce.ext rfl rfl (map_mul _ _ _)
end Ce

namespace SC
/-- the strict (2,1)-category -/
def S (D : SC) : Cells.{0,0,0} D.Ob where
  C x y := Ce (D.H x y)
  s a := a.s
  t a := a.t
  i f := ⟨f, f, 1, .one f⟩
  v := Ce.v
  n a := ⟨a.t, a.s, a.w⁻¹, .inv a.h⟩
  L f a := a.map (lam f _)
  R a g := a.map (rho _ g)
  s_i _ := rfl
  t_i _ := rfl
  s_v a b h := by rw [Ce.v_eq h]
  t_v a b h := by rw [Ce.v_eq h]
  s_n _ := rfl
  t_n _ := rfl
  v_assoc a b c h h' := by
    have h1 : (Ce.v a b).t = c.s := by rw [Ce.v_eq h]; exact h'
    have h2 : a.t = (Ce.v b c).s := by rw [Ce.v_eq h']; exact h
    rw [Ce.v_eq h1, Ce.v_eq h2]
    refine Ce.ext ?_ ?_ ?_
    · simp only [Ce.v_eq h]
    · simp only [Ce.v_eq h']
    · simp only [Ce.v_eq h, Ce.v_eq h', mul_assoc]
  i_v a := by
    rw [Ce.v_eq rfl]; exact Ce.ext rfl rfl (one_mul _)
  v_i a := by
    rw [Ce.v_eq rfl]; exact Ce.ext rfl rfl (mul_one _)
  n_v a := by
    rw [Ce.v_eq rfl]; exact Ce.ext rfl rfl (inv_mul_cancel _)
  v_n a := by
    rw [Ce.v_eq rfl]; exact Ce.ext rfl rfl (mul_inv_cancel _)
  s_L f a := lam_zero f a.s
  t_L f a := lam_zero f a.t
  s_R a g := rho_zero g a.s
  t_R a g := rho_zero g a.t
  L_i f g := Ce.ext (lam_zero f g) (lam_zero f g) (map_one _)
  R_i f g := Ce.ext (rho_zero g f) (rho_zero g f) (map_one _)
  L_v f a b h := Ce.map_v _ h
  R_v a b g h := Ce.map_v _ h
  L_id a := by
    refine Eq.trans ?_ (Ce.map_id a)
    exact congrArg (fun f => Ce.map f a) (lam_e _ _)
  R_id a := by
    refine Eq.trans ?_ (Ce.map_id a)
    exact congrArg (fun f => Ce.map f a) (rho_e _ _)
  L_comp f g a := by
    refine Eq.trans ?_ (Ce.map_comp _ _ a)
    exact congrArg (fun f => Ce.map f a) (lam_c _ _ _)
  R_comp a f g := by
    refine Eq.trans ?_ (Ce.map_comp _ _ a)
    exact congrArg (fun f => Ce.map f a) (rho_c _ _ _)
  L_R f a g := by
    refine (Ce.map_comp _ _ a).symm.trans (Eq.trans ?_ (Ce.map_comp _ _ a))
    exact congrArg (fun f => Ce.map f a) (lam_rho _ _).symm
  inter a b := by
    have h1 : (a.map (rho _ b.s)).t = (b.map (lam a.t _)).s := (rho_zero b.s a.t).trans (lam_zero a.t b.s).symm
    have h2 : (b.map (lam a.s _)).t = (a.map (rho _ b.t)).s := (lam_zero a.s b.t).trans (rho_zero b.t a.s).symm
    rw [Ce.v_eq h1, Ce.v_eq h2]
    refine Ce.ext ((rho_zero b.s a.s).trans (lam_zero a.s b.s).symm) ((lam_zero a.t b.t).trans (rho_zero b.t a.t).symm) ?_
    exact exch a.h b.h
end SC

end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

lemma NS.ext_le {Γ : Gd} {n : ℕ} {z z' : NS Γ n} (ho : ∀ i, z.o i = z'.o i) (h : ∀ i j, i ≤ j → z.g i j = z'.g i j) : z = z' := by
  refine NS.ext (funext ho) (funext fun i => funext fun j => ?_)
  rcases le_total i j with hij | hij
  · exact h i j hij
  · rw [← z.g_inv, ← z'.g_inv, h j i hij]

/-- thin wide subgroupoids -/
structure TR (X : SSet.{0}) where
  R : V0 X → V0 X → GG X → Prop
  hh : ∀ {x y g}, R x y g → HH X x y g
  one : ∀ x, R x x 1
  mul : ∀ {x y z g h}, R x y g → R y z h → R x z (g * h)
  inv : ∀ {x y g}, R x y g → R y x g⁻¹
  thin : ∀ {x g}, R x x g → g = 1

namespace TR
variable {X : SSet.{0}} (T : TR X)
def st (n : ℕ) : Setoid (NS (PI X) n) where
  r z z' := ∃ k : Fin (n+1) → GG X, (∀ i, T.R (z.o i) (z'.o i) (k i)) ∧ ∀ i j, z.g i j * k j = k i * z'.g i j
  iseqv := by
    refine ⟨fun z => ⟨fun _ => 1, fun i => T.one _, fun i j => by simp⟩, ?_, ?_⟩
    · rintro z z' ⟨k, h1, h2⟩
      refine ⟨fun i => (k i)⁻¹, fun i => T.inv (h1 i), fun i j => ?_⟩
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, h2, inv_mul_cancel_left]
    · rintro z z' z'' ⟨k, h1, h2⟩ ⟨k', h1', h2'⟩
      refine ⟨fun i => k i * k' i, fun i => T.mul (h1 i) (h1' i), fun i j => ?_⟩
      rw [← mul_assoc, h2, mul_assoc, h2', mul_assoc]

lemma st_pull {n m : ℕ} (θ : Fin (m+1) → Fin (n+1)) {z z' : NS (PI X) n} (h : (T.st n).r z z') :
    (T.st m).r (NS.pull θ z) (NS.pull θ z') := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨fun i => k (θ i), fun i => h1 _, fun i j => h2 _ _⟩

/-- the quotient of the nerve -/
def E : SSet.{0} where
  obj n := Quotient (T.st n.unop.len)
  map θ := ↾(Quotient.map (NS.pull (fun i => θ.unop.toOrderHom i)) (fun _ _ h => T.st_pull _ h))
  map_id _ := by ext ⟨z⟩; rfl
  map_comp _ _ := by ext ⟨z⟩; rfl

def pr : N (PI X) ⟶ T.E := mkHom (fun n (z : NS (PI X) n.unop.len) => Quotient.mk (T.st n.unop.len) z) (fun _ _ _ _ => rfl)

def obs : Setoid (V0 X) where
  r x y := ∃ g, T.R x y g
  iseqv := ⟨fun x => ⟨1, T.one x⟩, fun ⟨g, h⟩ => ⟨_, T.inv h⟩, fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨_, T.mul h h'⟩⟩
def rp (x : V0 X) : V0 X := (Quotient.mk T.obs x).out
lemma rp_ex (x : V0 X) : ∃ g, T.R x (T.rp x) g := Quotient.exact (s := T.obs) (Quotient.out_eq (s := T.obs) (Quotient.mk T.obs x)).symm
def ka (x : V0 X) : GG X := (T.rp_ex x).choose
lemma ka_spec (x : V0 X) : T.R x (T.rp x) (T.ka x) := (T.rp_ex x).choose_spec
lemma rp_eq {x y g} (h : T.R x y g) : T.rp x = T.rp y := congrArg Quotient.out (Quotient.sound (s := T.obs) ⟨g, h⟩)
lemma ka_eq {x y g} (h : T.R x y g) : g * T.ka y = T.ka x := by
  have h1 := T.mul h (T.ka_spec y)
  rw [← T.rp_eq h] at h1
  have := T.thin (T.mul (T.inv (T.ka_spec x)) h1)
  exact (inv_mul_eq_one.1 this).symm

def sc0 {n : ℕ} (z : NS (PI X) n) : NS (PI X) n where
  o i := T.rp (z.o i)
  g i j := (T.ka (z.o i))⁻¹ * z.g i j * T.ka (z.o j)
  mul i j k := by rw [← z.mul i j k]; group
  mem i j := .mul (.mul (.inv (T.hh (T.ka_spec _))) (z.mem i j)) (T.hh (T.ka_spec _))
lemma sc0_eq {n : ℕ} {z z' : NS (PI X) n} (h : (T.st n).r z z') : T.sc0 z = T.sc0 z' := by
  obtain ⟨k, h1, h2⟩ := h
  refine NS.ext (funext fun i => T.rp_eq (h1 i)) (funext fun i => funext fun j => ?_)
  change (T.ka (z.o i))⁻¹ * z.g i j * T.ka (z.o j) = (T.ka (z'.o i))⁻¹ * z'.g i j * T.ka (z'.o j)
  rw [← T.ka_eq (h1 i), ← T.ka_eq (h1 j), mul_assoc, ← mul_assoc (z.g i j), h2]
  group
def sc : T.E ⟶ N (PI X) := mkHom (fun n => Quotient.lift (T.sc0 (n := n.unop.len)) (fun _ _ h => T.sc0_eq h)) (by
  rintro n m θ ⟨z⟩; rfl)

lemma we_pr : WE T.pr := by
  refine we_of_inv _ T.sc ?_ ?_
  · symm
    refine Coh.hT (coh_iff.2 ⟨fun z => T.ka (co (𝟙 (N (PI X))) z), fun z => T.hh (T.ka_spec _), fun e => ?_⟩)
    change (e : NS (PI X) 1).g 0 1 * T.ka ((e : NS (PI X) 1).o 1) = T.ka ((e : NS (PI X) 1).o 0) * ((T.ka ((e : NS (PI X) 1).o 0))⁻¹ * (e : NS (PI X) 1).g 0 1 * T.ka ((e : NS (PI X) 1).o 1))
    group
  · congr 1
    refine hom_ext' (fun n z => ?_)
    induction z using Quotient.ind with
    | _ z =>
      refine Quotient.sound (s := T.st n.unop.len) ((T.st n.unop.len).symm ⟨fun i => T.ka (z.o i), fun i => T.ka_spec _, fun i j => ?_⟩)
      change z.g i j * T.ka (z.o j) = T.ka (z.o i) * ((T.ka (z.o i))⁻¹ * z.g i j * T.ka (z.o j))
      group
end TR

section
/-- products -/
def PR (X Y : SSet.{0}) : SSet.{0} where
  obj n := X.obj n × Y.obj n
  map θ := ↾(fun p => (X.map θ p.1, Y.map θ p.2))
  map_id n := by ext p <;> simp
  map_comp a b := by ext p <;> simp
variable {X Y Z : SSet.{0}}
def pr1 : PR X Y ⟶ X := mkHom (fun _ p => p.1) (fun _ _ _ _ => rfl)
def pai (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ PR X Y := mkHom (fun _ z => (f.app _ z, g.app _ z)) (fun _ _ θ z => by
  rw [hom_nat, hom_nat]; rfl)

/-- the contractible envelope -/
def J (F : SSet.{0}) : SSet.{0} where
  obj n := ∀ M' : SimplexCategory, (M' ⟶ n.unop) → Option (F.obj (op M'))
  map θ := ↾(fun j M' a => j M' (a ≫ θ.unop))
  map_id n := by refine ConcreteCategory.hom_ext _ _ (fun j => ?_); funext M' a; exact congrArg _ (Category.comp_id a)
  map_comp a b := by refine ConcreteCategory.hom_ext _ _ (fun j => ?_); funext M' c; exact congrArg (j M') (Category.assoc c b.unop a.unop).symm
def jja (F : SSet.{0}) : F ⟶ J F := mkHom (fun n f M' a => some (ac (M := n.unop) f a)) (fun n m θ f => by
  funext M' a; exact congrArg some (ac_ac (M := n.unop) f θ.unop a))
def sta (F : SSet.{0}) (n) : (J F).obj n := fun _ _ => none

open Classical in
def Jh (F : SSet.{0}) {M : SimplexCategory} (j : (J F).obj (op M)) (χ : Fin (M.len+1) →o Fin 2) : (J F).obj (op M) :=
  fun M' a => if ∀ i, χ (a.toOrderHom i) = 0 then j M' a else none
lemma Jh_nat (F : SSet.{0}) {M M' : SimplexCategory} (a : M' ⟶ M) (j : (J F).obj (op M)) (χ : Fin (M.len+1) →o Fin 2) :
    Jh F ((J F).map a.op j) (χ.comp a.toOrderHom) = (J F).map a.op (Jh F j χ) := rfl
lemma Jh_zero (F : SSet.{0}) {M : SimplexCategory} (j : (J F).obj (op M)) : Jh F j ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ = j := by
  funext M' a; exact if_pos (fun _ => rfl)
lemma Jh_one (F : SSet.{0}) {M : SimplexCategory} (j : (J F).obj (op M)) : Jh F j ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ = sta F _ := by
  funext M' a; exact if_neg (fun h => absurd (show (1 : Fin 2) = 0 from h 0) (by decide))

def ins (X F : SSet.{0}) : X ⟶ PR X (J F) := mkHom (fun n x => (x, sta F n)) (fun _ _ _ _ => rfl)
lemma we_pr1 (X F : SSet.{0}) : WE (pr1 (X := X) (Y := J F)) := by
  refine we_of_inv _ (ins X F) ?_ rfl
  refine (SH.hT ⟨fun M (p : X.obj (op M) × (J F).obj (op M)) χ => (p.1, Jh F p.2 χ), fun M M' a p χ => rfl, fun M (p : X.obj (op M) × (J F).obj (op M)) => ?_, fun M (p : X.obj (op M) × (J F).obj (op M)) => ?_⟩).symm
  · exact Prod.ext rfl (Jh_zero F p.2)
  · exact Prod.ext rfl (Jh_one F p.2)
end

/-- simplicial presheaves -/
structure SP (D : SC) where
  F : D.Ob → SSet.{0}
  a : ∀ {x y : D.Ob} {M : SimplexCategory}, (D.H x y).obj (op M) → (F y).obj (op M) → (F x).obj (op M)
  ac_a : ∀ {x y : D.Ob} {M M' : SimplexCategory} (f : (D.H x y).obj (op M)) (z : (F y).obj (op M)) (θ : M' ⟶ M), ac (a f z) θ = a (ac f θ) (ac z θ)
  ea : ∀ {x : D.Ob} {M : SimplexCategory} (z : (F x).obj (op M)), a (D.e x M) z = z
  aa : ∀ {w x y : D.Ob} {M : SimplexCategory} (f : (D.H w x).obj (op M)) (g : (D.H x y).obj (op M)) (z : (F y).obj (op M)), a (D.c f g) z = a f (a g z)

/-- injectively fibrant representables: retracts -/
def IF (D : SC) (b : D.Ob) : Prop := ∀ (P : SP D) (i : ∀ x, D.H x b ⟶ P.F x),
  (∀ (x y : D.Ob) (M : SimplexCategory) (f : (D.H x y).obj (op M)) (g : (D.H y b).obj (op M)), (i x).app _ (D.c f g) = P.a f ((i y).app _ g)) →
  (∀ (x : D.Ob) (M : SimplexCategory) (g g' : (D.H x b).obj (op M)), (i x).app _ g = (i x).app _ g' → g = g') → (∀ x, WE (i x)) →
  ∃ r : ∀ x, P.F x ⟶ D.H x b,
    (∀ (x y : D.Ob) (M : SimplexCategory) (f : (D.H x y).obj (op M)) (z : (P.F y).obj (op M)), (r x).app _ (P.a f z) = D.c f ((r y).app _ z)) ∧
    ∀ (x : D.Ob) (M : SimplexCategory) (g : (D.H x b).obj (op M)), (r x).app _ ((i x).app _ g) = g

lemma cl_dg {X : SSet.{0}} (x : V0 X) : cl (dg x (.mk 1)) = 1 := by
  have := cl_mul (dg x (.mk 2))
  rw [ac_dg, ac_dg, ac_dg] at this
  exact mul_eq_left.1 this

lemma uu_o {X : SSet.{0}} {M : SimplexCategory} (f : X.obj (op M)) (i) : ((uu X).app _ f : NS (PI X) M.len).o i = ac f (vx i) := by
  rw [← co_ac]; exact co_uu _
lemma uu_g {X : SSet.{0}} {M : SimplexCategory} (f : X.obj (op M)) (i j h) : ((uu X).app _ f : NS (PI X) M.len).g i j = cl (ac f (ed i j h)) := by
  rw [← cg_ac _ _ _ _ h]; exact cg_uu _

namespace SC
variable {D : SC}
lemma lam_mem {x y z : D.Ob} (d : V0 (D.H x y)) {f f' : V0 (D.H y z)} {w} (h : HH _ f f' w) : HH _ (D.c d f) (D.c d f') (pf (lam d z) w) := by
  have := pf_mem (lam d z) h; rwa [lam_zero, lam_zero] at this
lemma rho_mem {x y z : D.Ob} (d : V0 (D.H y z)) {f f' : V0 (D.H x y)} {w} (h : HH _ f f' w) : HH _ (D.c f d) (D.c f' d) (pf (rho x d) w) := by
  have := pf_mem (rho x d) h; rwa [rho_zero, rho_zero] at this
lemma pf_lam_c {w x y z : D.Ob} (f : V0 (D.H w x)) (g : V0 (D.H x y)) (v) : pf (lam (D.c f g) z) v = pf (lam f z) (pf (lam g z) v) := by
  rw [lam_c, pf_comp]
lemma pf_rho_c {w x y z : D.Ob} (f : V0 (D.H x y)) (g : V0 (D.H y z)) (v) : pf (rho w (D.c f g)) v = pf (rho w g) (pf (rho w f) v) := by
  rw [rho_c, pf_comp]
lemma pf_lam_rho {w x y z : D.Ob} (f : V0 (D.H w x)) (g : V0 (D.H y z)) (v) : pf (rho w g) (pf (lam f y) v) = pf (lam f z) (pf (rho x g) v) := by
  rw [← pf_comp, lam_rho, pf_comp]
lemma pf_lam_e {x y : D.Ob} (v) : pf (lam (D.e x _) y) v = v := by rw [lam_e, pf_id]
lemma pf_rho_e {x y : D.Ob} (v) : pf (rho x (D.e y _)) v = v := by rw [rho_e, pf_id]

/-- horizontal composition of simplices of nerves -/
def hc {x y z : D.Ob} {n : ℕ} (u : NS (PI (D.H x y)) n) (v : NS (PI (D.H y z)) n) : NS (PI (D.H x z)) n where
  o i := D.c (u.o i) (v.o i)
  g i j := pf (lam (u.o i) z) (v.g i j) * pf (rho x (v.o j)) (u.g i j)
  mul i j k := by
    have := exch (u.mem i j) (v.mem j k)
    rw [mul_assoc, ← mul_assoc (pf (rho x (v.o j)) (u.g i j)), this, ← u.mul i j k, ← v.mul i j k, map_mul, map_mul]
    simp only [mul_assoc]
  mem i j := .mul (lam_mem _ (v.mem i j)) (rho_mem _ (u.mem i j))

lemma hc_assoc {w x y z : D.Ob} {n : ℕ} (a : NS (PI (D.H w x)) n) (u : NS (PI (D.H x y)) n) (v : NS (PI (D.H y z)) n) :
    hc (hc a u) v = hc a (hc u v) := by
  refine NS.ext (funext fun i => D.assoc _ _ _) (funext fun i => funext fun j => ?_)
  change pf (lam (D.c (a.o i) (u.o i)) z) (v.g i j) * pf (rho w (v.o j)) (pf (lam (a.o i) y) (u.g i j) * pf (rho w (u.o j)) (a.g i j)) =
    pf (lam (a.o i) z) (pf (lam (u.o i) z) (v.g i j) * pf (rho x (v.o j)) (u.g i j)) * pf (rho w (D.c (u.o j) (v.o j))) (a.g i j)
  rw [pf_lam_c, pf_rho_c, map_mul, map_mul, pf_lam_rho, mul_assoc]

lemma hc_uu {x y z : D.Ob} {M : SimplexCategory} (f : (D.H x y).obj (op M)) (g : (D.H y z).obj (op M)) :
    ((uu _).app _ (D.c f g) : NS (PI (D.H x z)) M.len) = hc ((uu _).app _ f) ((uu _).app _ g) := by
  refine NS.ext_le (fun i => ?_) (fun i j h => ?_)
  · change _ = D.c (((uu _).app _ f : NS (PI (D.H x y)) M.len).o i) (((uu _).app _ g : NS (PI (D.H y z)) M.len).o i)
    rw [uu_o, uu_o, uu_o, D.ac_c]
  · change _ = pf (lam (((uu _).app _ f : NS (PI (D.H x y)) M.len).o i) z) (((uu _).app _ g : NS (PI (D.H y z)) M.len).g i j) *
      pf (rho x (((uu _).app _ g : NS (PI (D.H y z)) M.len).o j)) (((uu _).app _ f : NS (PI (D.H x y)) M.len).g i j)
    rw [uu_o, uu_o, uu_g _ _ _ h, uu_g _ _ _ h, uu_g _ _ _ h, pf_cl, pf_cl, D.ac_c, ← exch2, lam_app, rho_app]
    rw [s1, t1, ac_ac, ac_ac, d1_ed, d0_ed]

lemma hc_e {x y : D.Ob} {M : SimplexCategory} (v : NS (PI (D.H x y)) M.len) : hc ((uu _).app _ (D.e x M) : NS (PI (D.H x x)) M.len) v = v := by
  refine NS.ext_le (fun i => ?_) (fun i j h => ?_)
  · change D.c (((uu _).app _ (D.e x M) : NS (PI (D.H x x)) M.len).o i) (v.o i) = _
    rw [uu_o, D.ac_e, D.ec]
  · change pf (lam (((uu _).app _ (D.e x M) : NS (PI (D.H x x)) M.len).o i) y) (v.g i j) * pf (rho x (v.o j)) (((uu _).app _ (D.e x M) : NS (PI (D.H x x)) M.len).g i j) = _
    rw [uu_o, uu_g _ _ _ h, D.ac_e, D.ac_e, pf_lam_e, ← dg_e, cl_dg, map_one, mul_one]
end SC

end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

lemma ac_fst {X Y : SSet.{0}} {M M' : SimplexCategory} (p : X.obj (op M)) (q : Y.obj (op M)) (a : M' ⟶ M) :
    ac (X := PR X Y) (M := M) (p, q) a = (ac p a, ac q a) := rfl

namespace SC
variable {D : SC} {b : D.Ob}

/-- compatible families of thin subgroupoids -/
def TE (T : ∀ x, TR (D.H x b)) : Prop := ∀ (x y : D.Ob) (d : V0 (D.H x y)) (f f' : V0 (D.H y b)) (k : GG (D.H y b)),
  (T y).R f f' k → (T x).R (D.c d f) (D.c d f') (pf (lam d b) k)

lemma hc_st {T : ∀ x, TR (D.H x b)} (hT : TE T) {x y : D.Ob} {n : ℕ} (u : NS (PI (D.H x y)) n) {z z' : NS (PI (D.H y b)) n}
    (h : ((T y).st n).r z z') : ((T x).st n).r (hc u z) (hc u z') := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨fun i => pf (lam (u.o i) b) (k i), fun i => hT _ _ _ _ _ _ (h1 i), fun i j => ?_⟩
  have := exch (u.mem i j) ((T y).hh (h1 j))
  change pf (lam (u.o i) b) (z.g i j) * pf (rho x (z.o j)) (u.g i j) * pf (lam (u.o j) b) (k j) =
    pf (lam (u.o i) b) (k i) * (pf (lam (u.o i) b) (z'.g i j) * pf (rho x (z'.o j)) (u.g i j))
  rw [mul_assoc, this, ← mul_assoc, ← map_mul, h2, map_mul, mul_assoc]

/-- the extended presheaf -/
def EP (T : ∀ x, TR (D.H x b)) (hT : TE T) : SP D where
  F x := PR (T x).E (J (D.H x b))
  a {x y M} d p := ((Quotient.map (hc ((uu _).app _ d)) (fun _ _ h => hc_st hT _ h) (p : Quotient ((T y).st M.len) × (J (D.H y b)).obj (op M)).1,
    fun M' θ => ((p : Quotient ((T y).st M.len) × (J (D.H y b)).obj (op M)).2 M' θ).map (fun g => D.c (ac d θ) g)) :
      Quotient ((T x).st M.len) × (J (D.H x b)).obj (op M))
  ac_a {x y M M'} f z θ := by
    obtain ⟨⟨z⟩, j⟩ := z
    refine Prod.ext ?_ ?_
    · refine Quotient.sound (s := (T x).st M'.len) ?_
      have : ((uu _).app _ (ac f θ) : NS (PI (D.H x y)) M'.len) = NS.pull (fun i => θ.toOrderHom i) ((uu _).app _ f) := ac_hom (uu _) f θ
      change ((T x).st M'.len).r (NS.pull _ (hc ((uu _).app _ f) z)) (hc ((uu _).app _ (ac f θ) : NS (PI (D.H x y)) M'.len) (NS.pull _ z))
      rw [this]
      exact ((T x).st M'.len).refl _
    · funext M'' a
      change (j M'' (a ≫ θ)).map (fun g => D.c (ac f (a ≫ θ)) g) = (j M'' (a ≫ θ)).map (fun g => D.c (ac (ac f θ) a) g)
      rw [ac_ac]
  ea {x M} z := by
    obtain ⟨⟨z⟩, j⟩ := z
    refine Prod.ext ?_ ?_
    · refine congrArg (Quotient.mk ((T x).st M.len)) ?_
      exact hc_e z
    · funext M' a
      change (j M' a).map (fun g => D.c (ac (D.e x M) a) g) = j M' a
      rw [D.ac_e]; simp only [D.ec]; exact congrFun Option.map_id _
  aa {w x y M} f g z := by
    obtain ⟨⟨z⟩, j⟩ := z
    refine Prod.ext ?_ ?_
    · refine congrArg (Quotient.mk ((T w).st M.len)) ?_
      exact (congrArg (fun q : NS (PI (D.H w y)) M.len => hc q z) (hc_uu f g)).trans (hc_assoc _ _ _)
    · funext M' a
      change (j M' a).map (fun h => D.c (ac (D.c f g) a) h) = ((j M' a).map (fun h => D.c (ac g a) h)).map (fun h => D.c (ac f a) h)
      rw [Option.map_map]; congr 1; funext h
      change _ = D.c (ac f a) (D.c (ac g a) h)
      rw [D.ac_c, D.assoc]

/-- the inclusion -/
def EI (T : ∀ x, TR (D.H x b)) (x : D.Ob) : D.H x b ⟶ PR (T x).E (J (D.H x b)) := pai (uu _ ≫ (T x).pr) (jja _)

lemma we_EI (T : ∀ x, TR (D.H x b)) (x : D.Ob) (hQ : Q (D.H x b)) : WE (EI T x) := by
  have h : EI T x ≫ pr1 = uu _ ≫ (T x).pr := rfl
  refine (we_pr1 _ _).of_right ?_
  rw [h]
  exact WE.comp hQ (T x).we_pr

lemma EI_eq (T : ∀ x, TR (D.H x b)) (hT : TE T) (x y : D.Ob) (M : SimplexCategory) (f : (D.H x y).obj (op M)) (g : (D.H y b).obj (op M)) :
    (EI T x).app _ (D.c f g) = (EP T hT).a f ((EI T y).app _ g) := by
  refine Prod.ext ?_ ?_
  · refine congrArg (Quotient.mk ((T x).st M.len)) ?_
    exact hc_uu f g
  · funext M' a
    exact congrArg some (D.ac_c f g a)

lemma EI_inj (T : ∀ x, TR (D.H x b)) (x : D.Ob) (M : SimplexCategory) (g g' : (D.H x b).obj (op M)) (h : (EI T x).app _ g = (EI T x).app _ g') : g = g' := by
  have h2 := congrFun (congrFun (congrArg Prod.snd h) M) (𝟙 M)
  have h3 : ac g (𝟙 M) = ac g' (𝟙 M) := Option.some.inj h2
  rwa [ac_id, ac_id] at h3

/-- the fibrancy lemma -/
theorem FLe (hI : IF D b) (hQ : ∀ x, Q (D.H x b)) (T : ∀ x, TR (D.H x b)) (hT : TE T) :
    ∃ c : V0 (D.H b b), (∃ w, HH _ (D.e b _) c w) ∧ ∀ x f f' k, (T x).R f f' k → D.c f c = D.c f' c ∧ pf (rho x c) k = 1 := by
  obtain ⟨r, hr, hri⟩ := hI (EP T hT) (EI T) (EI_eq T hT) (EI_inj T) (fun x => we_EI T x (hQ x))
  let m : ∀ x, N (PI (D.H x b)) ⟶ D.H x b := fun x => ((T x).pr ≫ ins _ _) ≫ r x
  let c : V0 (D.H b b) := (m b).app _ ((uu _).app _ (D.e b (.mk 0)))
  have key : ∀ x, uu _ ≫ m x = rho x c := by
    intro x
    refine hom_ext' (fun n f => ?_)
    induction n using Opposite.rec with
    | op M =>
    rw [rho_app]
    have h1 : dg c M = (m b).app _ ((uu _).app _ (D.e b M)) := by
      change ac ((m b).app _ ((uu _).app _ (D.e b (.mk 0)))) (cst M) = _
      rw [← ac_hom, ← ac_hom, D.ac_e]
    rw [h1]
    refine Eq.trans ?_ (hr x b M f _)
    refine congrArg (fun p => (r x).app (op M) p) ?_
    refine Prod.ext ?_ ?_
    · refine congrArg (Quotient.mk ((T x).st M.len)) ?_
      refine Eq.trans ?_ (hc_uu f (D.e b M))
      rw [D.ce]; rfl
    · rfl
  have mm : ∀ x {n : ℕ} {z z' : NS (PI (D.H x b)) n}, ((T x).st n).r z z' →
      (m x).app (op (.mk n)) z = (m x).app (op (.mk n)) z' := by
    intro x n z z' h
    refine congrArg (fun p => (r x).app (op (.mk n)) p) ?_
    refine Prod.ext ?_ rfl
    exact Quotient.sound (s := (T x).st n) h
  refine ⟨c, ?_, ?_⟩
  · let e1 := D.e b (.mk 1)
    let E : E1 (D.H b b) := (r b).app _ (((T b).pr.app _ ((uu _).app _ e1), Jh _ ((jja _).app _ e1) OrderHom.id) : _ × _)
    have hE := HH.edge E
    have hs : s1 E = D.e b (.mk 0) := by
      refine Eq.trans ?_ (hri b (.mk 0) (D.e b (.mk 0)))
      refine (ac_hom (r b) _ _).symm.trans ?_
      refine congrArg (fun p => (r b).app (op (.mk 0)) p) ?_
      refine Prod.ext ?_ ?_
      · change ac ((T b).pr.app _ ((uu _).app _ e1)) _ = (T b).pr.app _ ((uu _).app _ (D.e b (.mk 0)))
        rw [← ac_hom, ← ac_hom, D.ac_e]
      · change ac (Jh _ ((jja _).app _ e1) OrderHom.id) _ = (jja _).app _ (D.e b (.mk 0))
        refine (Jh_nat _ (SimplexCategory.δ 1) ((jja _).app _ e1) OrderHom.id).symm.trans ?_
        refine Eq.trans ?_ (Jh_zero _ _)
        have h2 : (J (D.H b b)).map (SimplexCategory.δ 1).op ((jja _).app _ e1) = (jja _).app _ (D.e b (.mk 0)) :=
          (ac_hom (jja _) e1 _).symm.trans (by rw [D.ac_e])
        rw [h2]
        congr 1
        ext i; fin_cases i; rfl
    have ht : t1 E = c := by
      refine (ac_hom (r b) _ _).symm.trans ?_
      refine congrArg (fun p => (r b).app (op (.mk 0)) p) ?_
      refine Prod.ext ?_ ?_
      · change ac ((T b).pr.app _ ((uu _).app _ e1)) _ = (T b).pr.app _ ((uu _).app _ (D.e b (.mk 0)))
        rw [← ac_hom, ← ac_hom, D.ac_e]
      · refine (Jh_nat _ (SimplexCategory.δ 0) ((jja _).app _ e1) OrderHom.id).symm.trans ?_
        refine Eq.trans ?_ (Jh_one _ ((J (D.H b b)).map (SimplexCategory.δ 0).op ((jja _).app _ e1)))
        congr 1
        ext i; fin_cases i; rfl
    rw [hs, ht] at hE
    exact ⟨_, hE⟩
  · intro x f f' k hR
    have hk := (T x).hh hR
    have hst : ((T x).st 1).r (edN (Γ := PI (D.H x b)) hk) (edN (Γ := PI (D.H x b)) (HH.one f)) := by
      refine ⟨![1, k⁻¹], fun i => ?_, fun i j => ?_⟩
      · fin_cases i
        · exact (T x).one _
        · exact (T x).inv hR
      · change ((![1, k] : Fin 2 → GG (D.H x b)) i)⁻¹ * (![1, k] : Fin 2 → GG (D.H x b)) j * (![1, k⁻¹] : Fin 2 → GG (D.H x b)) j =
          (![1, k⁻¹] : Fin 2 → GG (D.H x b)) i * (((![1, 1] : Fin 2 → GG (D.H x b)) i)⁻¹ * (![1, 1] : Fin 2 → GG (D.H x b)) j)
        fin_cases i <;> fin_cases j <;> simp
    have hz := mm x hst
    have hco : ∀ f : V0 (D.H x b), co (𝟙 (N (PI (D.H x b)))) ((uu _).app _ f) = f := fun f => co_uu f
    have hhh : ∀ k, hh (𝟙 (N (PI (D.H x b)))) (pf (uu _) k) = k := fun k => by
      rw [← hh_comp, Category.comp_id]; exact hh_uu k
    have c1 : cl (X := N (PI (D.H x b))) (edN (Γ := PI (D.H x b)) hk) = pf (uu _) k := by
      refine cl_N (pf_mem (uu _) hk) _ (hco f).symm (hco f').symm ?_
      rw [hhh]
      change (1 : GG (D.H x b))⁻¹ * k = k; simp
    have c2 : cl (X := N (PI (D.H x b))) (edN (Γ := PI (D.H x b)) (HH.one f)) = 1 := by
      refine cl_N (.one ((uu _).app _ f)) _ (hco f).symm (hco f).symm ?_
      rw [map_one]
      change (1 : GG (D.H x b))⁻¹ * 1 = 1; simp
    constructor
    · rw [← rho_zero, ← rho_zero, ← key]
      refine mm x (n := 0) ⟨fun _ => k, fun i => ?_, fun i j => ?_⟩
      · have := hR
        have e1 := uu_o (M := .mk 0) f i
        have e2 := uu_o (M := .mk 0) f' i
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        rw [vx_id, ac_id] at e1 e2
        have tr : ∀ a a', a = f → a' = f' → (T x).R a a' k := by rintro _ _ rfl rfl; exact hR
        exact tr _ _ e1 e2
      · have hi : i = j := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        have g1 := NS.g_self ((uu _).app _ f : NS (PI (D.H x b)) 0) i
        have g2 := NS.g_self ((uu _).app _ f' : NS (PI (D.H x b)) 0) i
        exact (congrArg (· * k) g1).trans ((one_mul k).trans ((mul_one k).symm.trans (congrArg (k * ·) g2.symm)))
    · rw [← key, pf_comp, ← c1, pf_cl, hz, ← pf_cl, c2, map_one]
end SC

end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

namespace SC
theorem fl {D : SC} {b : D.Ob} (hI : IF D b) (hQ : ∀ x, Q (D.H x b)) : D.S.FL b := by
  intro K
  let T : ∀ x, TR (D.H x b) := fun x => 
    { R := fun f f' k => ∃ h : HH _ f f' k, K.r (x := x) (⟨f, f', k, h⟩ : Ce (D.H x b))
      hh := fun ⟨h, _⟩ => h
      one := fun f => ⟨.one f, K.is (Cells.is_i D.S f)⟩
      mul := by
        rintro f f' f'' g h ⟨h1, k1⟩ ⟨h2, k2⟩
        refine ⟨.mul h1 h2, ?_⟩
        have := K.v (x := x) (a := (⟨f, f', g, h1⟩ : Ce (D.H x b))) (a' := (⟨f', f'', h, h2⟩ : Ce (D.H x b))) rfl k1 k2
        have e : D.S.v (x := x) (y := b) (⟨f, f', g, h1⟩ : Ce (D.H x b)) (⟨f', f'', h, h2⟩ : Ce (D.H x b)) = (⟨f, f'', g * h, .mul h1 h2⟩ : Ce (D.H x b)) := Ce.v_eq rfl
        rwa [e] at this
      inv := by
        rintro f f' g ⟨h1, k1⟩
        exact ⟨.inv h1, K.n k1⟩
      thin := by
        rintro f g ⟨h1, k1⟩
        have := K.thin k1 rfl
        exact congrArg Ce.w this }
  have hT : TE T := by
    rintro x y d f f' k ⟨h1, k1⟩
    refine ⟨lam_mem d h1, ?_⟩
    have := K.L (y := x) (x := y) d k1
    have e : D.S.L (w := x) (x := y) (y := b) d (⟨f, f', k, h1⟩ : Ce (D.H y b)) = (⟨D.c d f, D.c d f', pf (lam d b) k, lam_mem d h1⟩ : Ce (D.H x b)) :=
      Ce.ext (lam_zero _ _) (lam_zero _ _) rfl
    rwa [e] at this
  obtain ⟨c, ⟨w, hw⟩, hc⟩ := FLe hI hQ T hT
  refine ⟨c, ⟨(⟨D.e b _, c, w, hw⟩ : Ce (D.H b b)), rfl, rfl⟩, fun x k hk => ?_⟩
  obtain ⟨e1, e2⟩ := hc x k.s k.t k.w ⟨k.h, hk⟩
  exact Ce.ext rfl ((rho_zero c k.t).trans (e1.symm.trans (rho_zero c k.s).symm)) e2

section
variable {D : SC}
def edSH {w x : D.Ob} (e : E1 (D.H w x)) (y : D.Ob) : SH (lam (s1 e) y) (lam (t1 e) y) where
  h M f χ := D.c (ac e (SimplexCategory.Hom.mk χ)) f
  nat M M' a f χ := by
    refine Eq.trans ?_ (D.ac_c (ac e (SimplexCategory.Hom.mk χ)) f a).symm
    rw [ac_ac]; rfl
  zero M f := by
    rw [lam_app, dg, ac_ac]; rfl
  one M f := by
    rw [lam_app, dg, ac_ac]; rfl
def edSH' {y z : D.Ob} (x : D.Ob) (e : E1 (D.H y z)) : SH (rho x (s1 e)) (rho x (t1 e)) where
  h M f χ := D.c f (ac e (SimplexCategory.Hom.mk χ))
  nat M M' a f χ := by
    refine Eq.trans ?_ (D.ac_c f (ac e (SimplexCategory.Hom.mk χ)) a).symm
    rw [ac_ac]; rfl
  zero M f := by
    rw [rho_app, dg, ac_ac]; rfl
  one M f := by
    rw [rho_app, dg, ac_ac]; rfl
lemma lam_hT {w x : D.Ob} (y : D.Ob) {d d' : V0 (D.H w x)} {k} (h : HH _ d d' k) : hT.map (lam d y) = hT.map (lam d' y) := by
  induction h with
  | edge e => exact (edSH e y).hT
  | one => rfl
  | mul _ _ h1 h2 => exact h1.trans h2
  | inv _ h => exact h.symm
lemma rho_hT {y z : D.Ob} (x : D.Ob) {d d' : V0 (D.H y z)} {k} (h : HH _ d d' k) : hT.map (rho x d) = hT.map (rho x d') := by
  induction h with
  | edge e => exact (edSH' x e).hT
  | one => rfl
  | mul _ _ h1 h2 => exact h1.trans h2
  | inv _ h => exact h.symm
lemma we_lam {w x : D.Ob} {d : w ⟶ x} (h : D.S.Eqv d) (y : D.Ob) : WE (lam (D := D) d y) := by
  obtain ⟨g, ⟨⟨a1, a2, a, ha⟩, h1, h2⟩, ⟨⟨b1, b2, b, hb⟩, h3, h4⟩⟩ := h
  change a1 = _ at h1; change a2 = D.c d g at h2; change b1 = _ at h3; change b2 = D.c g d at h4
  subst h1 h2 h3 h4
  refine we_of_inv _ (lam (D := D) g y) ?_ ?_
  · rw [← lam_c, ← lam_hT y hb]; exact congrArg _ (lam_e _ _)
  · rw [← lam_c, ← lam_hT y ha]; exact congrArg _ (lam_e _ _)
lemma we_rho {y z : D.Ob} {d : y ⟶ z} (h : D.S.Eqv d) (x : D.Ob) : WE (rho (D := D) x d) := by
  obtain ⟨g, ⟨⟨a1, a2, a, ha⟩, h1, h2⟩, ⟨⟨b1, b2, b, hb⟩, h3, h4⟩⟩ := h
  change a1 = _ at h1; change a2 = D.c d g at h2; change b1 = _ at h3; change b2 = D.c g d at h4
  subst h1 h2 h3 h4
  refine we_of_inv _ (rho (D := D) x g) ?_ ?_
  · rw [← rho_c, ← rho_hT x ha]; exact congrArg _ (rho_e _ _)
  · rw [← rho_c, ← rho_hT x hb]; exact congrArg _ (rho_e _ _)
end
end SC

/-- Dwyer-Kan equivalences -/
structure DK (A B : SC) where
  o : A.Ob → B.Ob
  m : ∀ x y, A.H x y ⟶ B.H (o x) (o y)
  m_c : ∀ {x y z : A.Ob} {M : SimplexCategory} (f : (A.H x y).obj (op M)) (g : (A.H y z).obj (op M)),
    (m x z).app _ (A.c f g) = B.c ((m x y).app _ f) ((m y z).app _ g)
  m_e : ∀ (x : A.Ob) (M : SimplexCategory), (m x x).app _ (A.e x M) = B.e (o x) M
  we : ∀ x y, WE (m x y)
  ho : ∀ y : B.Ob, ∃ (x : A.Ob) (f : o x ⟶ y), B.S.Eqv f

namespace DK
open SC
variable {A B : SC} (T : DK A B)
def F : A.Ob ⥤ B.Ob where
  obj := T.o
  map {x y} f := (T.m x y).app _ f
  map_id x := T.m_e x _
  map_comp f g := T.m_c f g

lemma m_lam {w x : A.Ob} (f : V0 (A.H w x)) (y : A.Ob) : lam f y ≫ T.m w y = T.m x y ≫ lam ((T.m w x).app _ f) (T.o y) := by
  refine hom_ext' (fun n h => ?_)
  refine (T.m_c (M := n.unop) (dg f n.unop) h).trans ?_
  rw [dg_hom]; rfl
lemma m_rho {y z : A.Ob} (x : A.Ob) (f : V0 (A.H y z)) : rho x f ≫ T.m x z = T.m x y ≫ rho (T.o x) ((T.m y z).app _ f) := by
  refine hom_ext' (fun n h => ?_)
  refine (T.m_c (M := n.unop) h (dg f n.unop)).trans ?_
  rw [dg_hom]; rfl

def cf : Cells.CF A.S B.S T.F where
  c {x y} a := Ce.map (T.m x y) a
  c_s _ := rfl
  c_t _ := rfl
  c_i f := Ce.ext rfl rfl (map_one _)
  c_v a b h := Ce.map_v _ h
  c_L {w x y} f a := (Ce.map_comp (lam f y) (T.m w y) a).symm.trans
    ((congrArg (fun q => Ce.map q a) (T.m_lam f y)).trans (Ce.map_comp _ _ a))
  c_R {x y z} a g := (Ce.map_comp (rho x g) (T.m x z) a).symm.trans
    ((congrArg (fun q => Ce.map q a) (T.m_rho x g)).trans (Ce.map_comp _ _ a))
  faith {x y a b} h1 h2 h := by
    obtain ⟨a1, a2, a, ha⟩ := a
    obtain ⟨b1, b2, b, hb⟩ := b
    change a1 = b1 at h1; change a2 = b2 at h2
    subst h1 h2
    exact Ce.ext rfl rfl ((T.we x y).faith ha hb (congrArg Ce.w h))
  full {x y} p q r h1 h2 := by
    obtain ⟨r1, r2, r, hr⟩ := r
    change r1 = _ at h1; change r2 = _ at h2
    subst h1 h2
    obtain ⟨v, hv, e⟩ := (T.we x y).full hr
    exact ⟨(⟨p, q, v, hv⟩ : Ce (A.H x y)), rfl, rfl, Ce.ext rfl rfl e⟩
  ess {x y} g := by
    obtain ⟨f, w, h⟩ := (T.we x y).ess g
    exact ⟨f, (⟨_, _, w, h⟩ : Ce (B.H (T.o x) (T.o y))), rfl, rfl⟩
end DK

/-- the full invariant -/
def Good (D : SC) : Prop := D.S.Inv ∧ ∀ x y, Q (D.H x y)

theorem DK.good {A B : SC} (T : DK A B) : Good A ↔ Good B := by
  constructor
  · rintro ⟨h, q⟩
    refine ⟨T.cf.push T.ho h, fun y y' => ?_⟩
    obtain ⟨x, f, hf⟩ := T.ho y
    obtain ⟨x', f', hf'⟩ := T.ho y'
    have h1 := (T.we x x').Q.1 (q x x')
    have h2 := (SC.we_rho hf' (T.o x)).Q.1 h1
    exact (SC.we_lam hf y').Q.2 h2
  · rintro ⟨h, q⟩
    exact ⟨T.cf.pull T.ho h, fun x x' => (T.we x x').Q.2 (q _ _)⟩

theorem Good.false {D : SC} (h : Good D) (hI : ∀ b, IF D b) : False :=
  h.1.false (fun b => SC.fl (hI b) (fun x => h.2 x b))
end

end OMAX
end

section
open CategoryTheory Opposite
namespace OMAX
noncomputable section

/-- the two-type -/
def G0 : Gd where
  Ob := ℤ
  G := ℂˣ
  H n m _ := Even (m - n)
  one _ := by simp
  mul {x y z _ _} h h' := by
    have := h.add h'
    rwa [show y - x + (z - y) = z - x by ring] at this
  inv {x y _} h := by
    have := h.neg
    rwa [neg_sub] at this

def II : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
lemma II2 : II ^ (2 : ℤ) = -1 := by
  ext; simp [II, Units.val_zpow_eq_zpow_val]
lemma II4 (n : ℤ) (h : (4 : ℤ) ∣ n) : II ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show (4 : ℤ) * k = 2 * (2 * k) by ring, zpow_mul, II2, zpow_mul]; simp

def ob {n : ℕ} (z : NS G0 n) (i : Fin (n+1)) : ℤ := z.o i
def lb {n : ℕ} (z : NS G0 n) (i j : Fin (n+1)) : ℂˣ := z.g i j
lemma ob_ev {n : ℕ} (z : NS G0 n) (i j) : Even (ob z j - ob z i) := z.mem i j
lemma lb_mul {n : ℕ} (z : NS G0 n) (i j k) : lb z i j * lb z j k = lb z i k := z.mul i j k

lemma lb_self {n : ℕ} (z : NS G0 n) (i) : lb z i i = 1 := z.g_self i

def cc {n : ℕ} (f g : NS G0 n) : NS G0 n where
  o i := (ob f i + ob g i : ℤ)
  g i j := (lb f i j * lb g i j * II ^ (ob f i * (ob g j - ob g i)) : ℂˣ)
  mul i j k := by
    change (lb f i j * lb g i j * II ^ (ob f i * (ob g j - ob g i))) * (lb f j k * lb g j k * II ^ (ob f j * (ob g k - ob g j))) = lb f i k * lb g i k * II ^ (ob f i * (ob g k - ob g i))
    rw [← lb_mul f i j k, ← lb_mul g i j k]
    have h : ob f j * (ob g k - ob g j) = ob f i * (ob g k - ob g j) + (ob f j - ob f i) * (ob g k - ob g j) := by ring
    have h4 : (4 : ℤ) ∣ (ob f j - ob f i) * (ob g k - ob g j) := by
      obtain ⟨a, ha⟩ := ob_ev f i j
      obtain ⟨b, hb⟩ := ob_ev g j k
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h' : ob f i * (ob g k - ob g i) = ob f i * (ob g j - ob g i) + ob f i * (ob g k - ob g j) := by ring
    rw [h, zpow_add, II4 _ h4, mul_one, h', zpow_add]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  mem i j := by
    have := (ob_ev f i j).add (ob_ev g i j)
    change Even ((ob f j + ob g j) - (ob f i + ob g i))
    rwa [show ob f j - ob f i + (ob g j - ob g i) = (ob f j + ob g j) - (ob f i + ob g i) by ring] at this

def ce0 (n : ℕ) : NS G0 n where
  o _ := (0 : ℤ)
  g _ _ := (1 : ℂˣ)
  mul _ _ _ := one_mul (1 : ℂˣ)
  mem _ _ := G0.one _

lemma ns0 {n : ℕ} {z z' : NS G0 n} (h : ∀ i, ob z i = ob z' i) (h' : ∀ i j, lb z i j = lb z' i j) : z = z' :=
  NS.ext (funext h) (funext fun i => funext fun j => h' i j)

/-- the counterexample -/
def CC : SC where
  Ob := PUnit
  H _ _ := N G0
  c f g := cc f g
  e _ M := ce0 M.len
  ac_c _ _ _ := rfl
  ac_e _ _ _ _ := rfl
  ec {_ _ M} f := by
    refine ns0 (fun i => ?_) (fun i j => ?_)
    · change 0 + ob (f : NS G0 M.len) i = _; rw [zero_add]
    · change 1 * lb (f : NS G0 M.len) i j * II ^ (0 * (ob (f : NS G0 M.len) j - ob (f : NS G0 M.len) i)) = _
      rw [zero_mul, zpow_zero, one_mul, mul_one]
  ce {_ _ M} f := by
    refine ns0 (fun i => ?_) (fun i j => ?_)
    · change ob (f : NS G0 M.len) i + 0 = _; rw [add_zero]
    · change lb (f : NS G0 M.len) i j * 1 * II ^ (ob (f : NS G0 M.len) i * (0 - 0)) = _
      rw [sub_zero, mul_zero, zpow_zero, mul_one, mul_one]
  assoc {_ _ _ _ M} f g h := by
    refine ns0 (fun i => ?_) (fun i j => ?_)
    · exact add_assoc (ob (f : NS G0 M.len) i) (ob (g : NS G0 M.len) i) (ob (h : NS G0 M.len) i)
    · generalize (f : NS G0 M.len) = f
      generalize (g : NS G0 M.len) = g
      generalize (h : NS G0 M.len) = h
      change (lb f i j * lb g i j * II ^ (ob f i * (ob g j - ob g i))) * lb h i j * II ^ ((ob f i + ob g i) * (ob h j - ob h i)) =
        lb f i j * (lb g i j * lb h i j * II ^ (ob g i * (ob h j - ob h i))) * II ^ (ob f i * ((ob g j + ob h j) - (ob g i + ob h i)))
      have e1 : (ob f i + ob g i) * (ob h j - ob h i) = ob f i * (ob h j - ob h i) + ob g i * (ob h j - ob h i) := by ring
      have e2 : ob f i * ((ob g j + ob h j) - (ob g i + ob h i)) = ob f i * (ob g j - ob g i) + ob f i * (ob h j - ob h i) := by ring
      rw [e1, e2, zpow_add, zpow_add]
      simp only [mul_assoc, mul_comm, mul_left_comm]

section
variable {Γ : Gd}
/-- labels of words -/
lemma ep_inj {x y : V0 (N Γ)} {w w'} (h : HH (N Γ) x y w) (h' : HH (N Γ) x y w') (e : hh (𝟙 (N Γ)) w = hh (𝟙 (N Γ)) w') : w = w' := by
  have h1 := cl_N h (edN (hh_mem (𝟙 (N Γ)) h)) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; simp)
  have h2 := cl_N h' (edN (hh_mem (𝟙 (N Γ)) h)) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; rw [e]; simp)
  exact h1.symm.trans h2
lemma ep_ex {x y : V0 (N Γ)} {g : Γ.G} (h : Γ.H ((x : NS Γ 0).o 0) ((y : NS Γ 0).o 0) g) : ∃ w, HH (N Γ) x y w ∧ hh (𝟙 (N Γ)) w = g := by
  have h1 := HH.edge (edN h)
  have h2 : s1 (edN h) = x := NS0_ext rfl
  have h3 : t1 (edN h) = y := NS0_ext rfl
  rw [h2, h3] at h1
  refine ⟨_, h1, ?_⟩
  rw [hh_cl]
  change (1 : Γ.G)⁻¹ * g = g; simp
lemma ep_map (f : N Γ ⟶ N Γ) {x y : V0 (N Γ)} {w} (h : HH (N Γ) x y w) :
    hh (𝟙 (N Γ)) (pf f w) = cg f (edN (hh_mem (𝟙 (N Γ)) h)) := by
  rw [← hh_comp, Category.comp_id]
  have h1 := cl_N h (edN (hh_mem (𝟙 (N Γ)) h)) rfl rfl (by change (1 : Γ.G)⁻¹ * _ = _; simp)
  exact (congrArg (hh f) h1).symm.trans (hh_cl f _)
end

def pp : CC.Ob := PUnit.unit

/-- the label of a cell -/
def ep (a : Ce (N G0)) : ℂˣ := hh (𝟙 (N G0)) a.w
def oo (x : V0 (N G0)) : ℤ := ob (x : NS G0 0) 0

lemma ep_L (d : V0 (N G0)) (a : Ce (N G0)) : ep (CC.S.L (w := pp) (x := pp) (y := pp) d a) = ep a * II ^ (oo d * (oo a.t - oo a.s)) := by
  refine (ep_map (SC.lam (D := CC) (w := pp) (x := pp) d pp) a.h).trans ?_
  refine (congrArg (fun q : ℂˣ => q * ((1 : ℂˣ)⁻¹ * ep a) * II ^ (oo d * (oo a.t - oo a.s))) (lb_self (d : NS G0 0) 0)).trans ?_
  simp
lemma ep_R (d : V0 (N G0)) (a : Ce (N G0)) : ep (CC.S.R (x := pp) (y := pp) (z := pp) a d) = ep a := by
  refine (ep_map (SC.rho (D := CC) (y := pp) (z := pp) pp d) a.h).trans ?_
  refine (congrArg (fun q : ℂˣ => ((1 : ℂˣ)⁻¹ * ep a) * q * II ^ (oo a.s * (oo d - oo d))) (lb_self (d : NS G0 0) 0)).trans ?_
  simp

lemma ep_v (a b : Ce (N G0)) (h : a.t = b.s) : ep (Ce.v a b) = ep a * ep b := by
  rw [Ce.v_eq h]; exact map_mul _ _ _

lemma units_root (u : ℂˣ) (n : ℕ) (hn : 1 ≤ n) : ∃ τ : ℂˣ, τ ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact u.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, by ext; simpa using hz⟩

def vtx (n : ℤ) : V0 (N G0) := (⟨fun _ => n, fun _ _ => (1 : ℂˣ), fun _ _ _ => one_mul (1 : ℂˣ), fun _ _ => G0.one _⟩ : NS G0 0)
lemma v_ext {x y : V0 (N G0)} (h : oo x = oo y) : x = y := NS0_ext h

theorem good_CC : Good CC := by
  refine ⟨⟨fun _ _ => ⟨vtx 0⟩, fun {x y} f => ?_, ⟨pp, ?_, ?_⟩⟩, fun _ _ => Q_N⟩
  · refine ⟨vtx (- oo f), ⟨CC.S.i (𝟙 x), rfl, ?_⟩, ⟨CC.S.i (𝟙 y), rfl, ?_⟩⟩
    · refine v_ext ?_
      change (0 : ℤ) = oo f + - oo f; simp
    · refine v_ext ?_
      change (0 : ℤ) = - oo f + oo f; simp
  · intro a a1 a2 n hn
    obtain ⟨u, hu⟩ := units_root (ep a) n hn
    obtain ⟨w, hw, e⟩ := ep_ex (Γ := G0) (x := vtx 0) (y := vtx 0) (g := u) (G0.one _)
    have hv : vtx 0 = 𝟙 pp := v_ext rfl
    let τ : Ce (N G0) := ⟨vtx 0, vtx 0, w, hw⟩
    have t1 : CC.S.s (x := pp) (y := pp) τ = 𝟙 _ := hv
    have t2 : CC.S.t (x := pp) (y := pp) τ = 𝟙 _ := hv
    refine ⟨τ, t1, t2, ?_⟩
    have hp : ∀ m, ep (CC.S.pw (b := pp) τ m) = u ^ m := by
      intro m
      induction m with
      | zero => exact (map_one (hh (𝟙 (N G0)))).trans (pow_zero u).symm
      | succ m ih =>
        have h1 := (Cells.pw_st t1 t2 m).2.trans t1.symm
        refine (ep_v _ _ h1).trans ?_
        rw [ih, pow_succ]; exact congrArg _ e
    have q1 := (Cells.pw_st t1 t2 n).1.trans a1.symm
    have q2 := (Cells.pw_st t1 t2 n).2.trans a2.symm
    have q3 : ep (CC.S.pw (b := pp) τ n) = ep a := (hp n).trans hu
    generalize CC.S.pw (b := pp) τ n = p at q1 q2 q3
    obtain ⟨p1, p2, p, hp⟩ := p
    obtain ⟨a1', a2', a, ha⟩ := a
    change p1 = a1' at q1; change p2 = a2' at q2
    subst q1 q2
    exact Ce.ext rfl rfl (ep_inj hp ha q3)
  · refine ⟨vtx 1, ?_, ?_⟩
    · obtain ⟨w, hw, -⟩ := ep_ex (Γ := G0) (x := CC.e pp (.mk 0)) (y := CC.c (x := pp) (y := pp) (z := pp) (M := .mk 0) (vtx 1) (vtx 1)) (g := (1 : ℂˣ)) (by
        change Even ((1 + 1 : ℤ) - 0); decide)
      exact ⟨(⟨_, _, w, hw⟩ : Ce (N G0)), rfl, rfl⟩
    · intro B b1 b2 e
      have e1 := congrArg ep e
      have h1 : oo (B : Ce (N G0)).s = 0 := congrArg oo b1
      have h2 : oo (B : Ce (N G0)).t = 1 + 1 := congrArg oo b2
      have e2 := (ep_L (vtx 1) B).symm.trans (e1.trans (ep_R (vtx 1) B))
      rw [h1, h2] at e2
      have e3 := mul_eq_left.1 e2
      change II ^ ((1 : ℤ) * (1 + 1 - 0)) = 1 at e3
      rw [show (1 : ℤ) * (1 + 1 - 0) = 2 by norm_num, II2] at e3
      have := congrArg Units.val e3
      norm_num at this
end

end OMAX
end

section
open CategoryTheory Opposite MonoidalCategory
namespace OMAX
noncomputable section
open OMA.S_mo_252433

/-- from enriched categories -/
def ofE (A : Type) [EnrichedCategory SSet.{0} A] : SC where
  Ob := A
  H x y := x ⟶[SSet.{0}] y
  c {x y z M} f g := (eComp SSet.{0} x y z).app (op M) (f, g)
  e x M := (eId SSet.{0} x).app (op M) PUnit.unit
  ac_c {x y z M M'} f g a := (hom_nat (eComp SSet.{0} x y z) a.op (f, g)).symm
  ac_e x M M' a := (hom_nat (eId SSet.{0} x) a.op PUnit.unit).symm
  ec {x y M} f := congrArg (fun k : (x ⟶[SSet.{0}] y) ⟶ (x ⟶[SSet.{0}] y) => k.app (op M) f) (e_id_comp SSet.{0} x y)
  ce {x y M} f := congrArg (fun k : (x ⟶[SSet.{0}] y) ⟶ (x ⟶[SSet.{0}] y) => k.app (op M) f) (e_comp_id SSet.{0} x y)
  assoc {x y z w M} f g h :=
    congrArg (fun k : ((x ⟶[SSet.{0}] y) ⊗ (y ⟶[SSet.{0}] z) ⊗ (z ⟶[SSet.{0}] w)) ⟶ (x ⟶[SSet.{0}] w) => k.app (op M) (f, (g, h))) (e_assoc SSet.{0} x y z w)

/-- to enriched categories -/
abbrev toE (D : SC) : EnrichedCategory SSet.{0} D.Ob where
  Hom x y := D.H x y
  id x := mkHom (fun n _ => D.e x n.unop) (fun n m θ _ => (D.ac_e x θ.unop).symm)
  comp x y z := mkHom (fun n (p : (D.H x y).obj n × (D.H y z).obj n) => D.c (M := n.unop) p.1 p.2)
    (fun n m θ p => (D.ac_c (M := n.unop) p.1 p.2 θ.unop).symm)
  id_comp x y := hom_ext' (fun n f => D.ec (M := n.unop) f)
  comp_id x y := hom_ext' (fun n f => D.ce (M := n.unop) f)
  assoc x y z w := hom_ext' (fun n p => D.assoc (M := n.unop) p.1 p.2.1 p.2.2)

lemma pi0_HH {X : SSet.{0}} {x y : V0 X} (h : SSet.π₀.mk x = SSet.π₀.mk y) : ∃ w, HH X x y w := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y h =>
    obtain ⟨e⟩ := h
    have h1 := HH.edge e.edge
    have h2 : s1 e.edge = x := e.src_eq
    have h3 : t1 e.edge = y := e.tgt_eq
    rw [h2, h3] at h1
    exact ⟨_, h1⟩
  | refl x => exact ⟨1, .one x⟩
  | symm _ _ _ h => obtain ⟨w, h⟩ := h; exact ⟨_, .inv h⟩
  | trans _ _ _ _ _ h1 h2 => obtain ⟨w, h1⟩ := h1; obtain ⟨w', h2⟩ := h2; exact ⟨_, .mul h1 h2⟩

lemma dk_of {A B : SimplicialCat} (h : DKMapExists A B) : Nonempty (DK (ofE A) (ofE B)) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨⟨F.obj, F.map, fun {x y z M} f g => ?_, fun x M => ?_, h1, fun y => ?_⟩⟩
  · exact congrArg (fun k => k.app (op M) (f, g)) (F.map_comp x y z)
  · exact congrArg (fun k => k.app (op M) PUnit.unit) (F.map_id x)
  · obtain ⟨x, f, g, e1, e2⟩ := h2 y
    obtain ⟨w1, k1⟩ := pi0_HH e1
    obtain ⟨w2, k2⟩ := pi0_HH e2
    exact ⟨x, f, g, ⟨(⟨_, _, _, .inv k1⟩ : Ce _), rfl, rfl⟩, ⟨(⟨_, _, _, .inv k2⟩ : Ce _), rfl, rfl⟩⟩

lemma if_of {A : SimplicialCat} (b : A) (h : InjectivelyFibrant (representable A b)) : IF (ofE A) b := by
  intro P i h1 h2 h3
  let P' : SPre A :=
    { obj := P.F
      act := fun x y => mkHom (fun n (p : (x ⟶[SSet.{0}] y).obj n × (P.F y).obj n) => P.a (x := x) (y := y) (M := n.unop) p.1 p.2)
        (fun n m θ p => (P.ac_a (x := x) (y := y) (M := n.unop) p.1 p.2 θ.unop).symm)
      unit := fun x => hom_ext' (fun n z => P.ea (x := x) (M := n.unop) z)
      assoc := fun x y z => hom_ext' (fun n p => P.aa (w := x) (x := y) (y := z) (M := n.unop) p.1 p.2.1 p.2.2) }
  let i' : Transformation (representable A b) P' :=
    { app := fun x => i x
      naturality := fun x y => hom_ext' (fun n p => h1 x y n.unop p.1 p.2) }
  have hm : ∀ x : A, Mono (i'.app x) ∧ WeakEquivalence (i'.app x) := by
    intro x
    refine ⟨?_, h3 x⟩
    have : ∀ n, Mono ((i'.app x).app n) := by
      intro n
      rw [mono_iff_injective]
      intro g g' e
      exact h2 x n.unop g g' e
    exact NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := h _ _ i' hm ⟨fun x => 𝟙 _, fun x y => by rfl⟩
  refine ⟨fun x => g.app x, fun x y M f z => ?_, fun x M z => ?_⟩
  · exact congrArg (fun k => k.app (op M) (f, z)) (g.naturality x y)
  · exact congrArg (fun k => k.app (op M) z) (hg x)

lemma good_gen {A B : SimplicialCat} (h : Relation.EqvGen DKMapExists A B) : Good (ofE A) ↔ Good (ofE B) := by
  induction h with
  | rel _ _ h => obtain ⟨T⟩ := dk_of h; exact T.good
  | refl _ => exact Iff.rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

def CS : SimplicialCat := ⟨CC.Ob, toE CC⟩

lemma good_CS : Good (ofE CS) := good_CC
end

end OMAX
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252433.main) := by
  intro h
  obtain ⟨D, h1, h2⟩ := h OMAX.CS
  exact ((OMAX.good_gen h1).1 OMAX.good_CS).false (fun b => OMAX.if_of b (h2 b))
