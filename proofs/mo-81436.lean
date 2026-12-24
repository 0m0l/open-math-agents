import OMAStatements.S_mo_81436

namespace OMA.S_mo_81436
open Filter IsDedekindDomain

abbrev GLn (n : ℕ) (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin n) R

section
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def gmap (f : R →+* S) : GLn n R →* GLn n S := Units.map f.mapMatrix.toMonoidHom

@[simp] lemma gmap_entry (f : R →+* S) (g : GLn n R) (i j : Fin n) :
    (gmap f g).val i j = f (g.val i j) := rfl

lemma eq_gmap (f : R →+* S) (g : GLn n R) (h : GLn n S)
    (he : ∀ i j, h.val i j = f (g.val i j)) : gmap f g = h :=
  Units.ext (Matrix.ext fun i j => (he i j).symm)

def smap (f : R →+* S) (s : SymmetricUnit n R) : SymmetricUnit n S :=
  ⟨gmap f s.val, Matrix.ext fun i j => congrArg f (congrFun (congrFun s.property i) j)⟩

lemma eq_smap (f : R →+* S) (s : SymmetricUnit n R) (t : SymmetricUnit n S)
    (he : ∀ i j, t.val.val i j = f (s.val.val i j)) : smap f s = t :=
  Subtype.ext (eq_gmap f s.val t.val he)

def acts (g s t : GLn n R) : Prop := t.val = g.val * s.val * g.val.transpose

lemma mapped_act (f : R →+* S) (g s t : GLn n R) :
    acts (gmap f g) (gmap f s) (gmap f t) ↔
    f.mapMatrix t.val = f.mapMatrix (g.val * s.val * g.val.transpose) := by
  rw [map_mul, map_mul]
  rfl

lemma matrix_inj (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (f.mapMatrix : Matrix (Fin n) (Fin n) R →+* _) := by
  intro x y h
  exact Matrix.ext fun i j => hf (congrFun (congrFun h i) j)

lemma congr_equiv : Equivalence (Congruent n (R := R)) where
  refl s := ⟨1, by simp⟩
  symm := by
    intro s t h
    obtain ⟨g, hg⟩ := h
    refine ⟨g⁻¹, ?_⟩
    rw [hg]
    calc
      s.val.val = ((g⁻¹).val * g.val) * s.val.val * ((g⁻¹).val * g.val).transpose := by
        rw [Units.inv_mul]; simp
      _ = (g⁻¹).val * (g.val * s.val.val * g.val.transpose) * (g⁻¹).val.transpose := by
        rw [Matrix.transpose_mul]; simp only [mul_assoc]
  trans := by
    intro s t u h₁ h₂
    obtain ⟨g, hg⟩ := h₁
    obtain ⟨k, hk⟩ := h₂
    refine ⟨k * g, ?_⟩
    rw [hk, hg, Units.val_mul, Matrix.transpose_mul]
    simp only [mul_assoc]

abbrev orb (s : SymmetricUnit n R) : Orbit n R := Quot.mk (Congruent n) s

lemma quot_eq_congr {s t : SymmetricUnit n R} : orb s = orb t ↔ Congruent n s t := by
  let r : Setoid (SymmetricUnit n R) := ⟨Congruent n, congr_equiv⟩
  exact ⟨fun h => Quotient.exact (s := r) h, Quot.sound⟩

lemma has_iff (f : R →+* S) (s : SymmetricUnit n R) (c : Orbit n S) :
    HasLocalClass n f s c ↔ orb (smap f s) = c := by
  constructor
  · rintro ⟨t, ht, he⟩
    rwa [eq_smap f s t he]
  · exact fun h => ⟨smap f s, h, fun _ _ => rfl⟩

lemma lift_sub {O : Subring R} (g : GLn n R)
    (hg : ∀ i j, g.val i j ∈ O) (hi : ∀ i j, g.inv i j ∈ O) :
    ∃ h : GLn n O, gmap O.subtype h = g := by
  let m : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨g.val i j, hg i j⟩
  let b : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨g.inv i j, hi i j⟩
  have inj := matrix_inj (n := n) O.subtype Subtype.val_injective
  have hm : O.subtype.mapMatrix m = g.val := rfl
  have hb : O.subtype.mapMatrix b = g.inv := rfl
  refine ⟨⟨m, b, inj ?_, inj ?_⟩, Units.ext hm⟩ <;>
    simp only [map_mul, map_one, hm, hb, g.val_inv, g.inv_val]

lemma symm_of_map (f : R →+* S) (hf : Function.Injective f) (g : GLn n R)
    (h : (gmap f g).val.IsSymm) : g.val.IsSymm :=
  Matrix.ext fun i j => hf (congrFun (congrFun h i) j)

lemma sub_acts {O : Subring R} {g s t : GLn n O}
    (h : acts (gmap O.subtype g) (gmap O.subtype s) (gmap O.subtype t)) : acts g s t :=
  matrix_inj O.subtype Subtype.val_injective ((mapped_act _ _ _ _).1 h)

end

lemma pick_ae {J : Type*} {T : J → Type*} (P Q : ∀ v, T v → Prop)
    (hp : ∀ v, ∃ t, P v t) (hq : ∀ᶠ v in cofinite, ∃ t, P v t ∧ Q v t) :
    ∃ t : ∀ v, T v, (∀ v, P v (t v)) ∧ ∀ᶠ v in cofinite, Q v (t v) := by
  classical
  have h : ∀ v, ∃ t, P v t ∧ ((∃ u, P v u ∧ Q v u) → Q v t) := by
    intro v
    by_cases hv : ∃ u, P v u ∧ Q v u
    · obtain ⟨t, ht, hu⟩ := hv
      exact ⟨t, ht, fun _ => hu⟩
    · obtain ⟨t, ht⟩ := hp v
      exact ⟨t, ht, fun h => (hv h).elim⟩
  choose t ht using h
  exact ⟨t, fun v => (ht v).1, hq.mono fun v hv => (ht v).2 hv⟩

section
variable {n : ℕ} {A I J : Type*} [CommRing A]
variable {K : I → Type*} [∀ v, CommRing (K v)]
variable {L : J → Type*} [∀ v, CommRing (L v)]

structure Coordinates (a : ∀ v, A →+* K v) (b : ∀ v, A →+* L v)
    (O : ∀ v, Subring (L v)) : Prop where
  sep : ∀ x y : A, (∀ v, a v x = a v y) → (∀ v, b v x = b v y) → x = y
  ae : ∀ x : A, ∀ᶠ v in cofinite, b v x ∈ O v
  glue : ∀ (x : ∀ v, K v) (y : ∀ v, L v), (∀ᶠ v in cofinite, y v ∈ O v) →
    ∃ z : A, (∀ v, a v z = x v) ∧ (∀ v, b v z = y v)

variable {O : ∀ v, Subring (L v)} {a : ∀ v, A →+* K v} {b : ∀ v, A →+* L v}

lemma mat_sep (h : Coordinates a b O) {m u : Matrix (Fin n) (Fin n) A}
    (ha : ∀ v, (a v).mapMatrix m = (a v).mapMatrix u)
    (hb : ∀ v, (b v).mapMatrix m = (b v).mapMatrix u) : m = u :=
  Matrix.ext fun i j => h.sep _ _ (fun v => congrFun (congrFun (ha v) i) j)
    (fun v => congrFun (congrFun (hb v) i) j)

lemma mat_glue (h : Coordinates a b O) (x : ∀ v, Matrix (Fin n) (Fin n) (K v))
    (y : ∀ v, Matrix (Fin n) (Fin n) (L v)) (hy : ∀ᶠ v in cofinite, ∀ i j, y v i j ∈ O v) :
    ∃ m : Matrix (Fin n) (Fin n) A,
      (∀ v, (a v).mapMatrix m = x v) ∧ (∀ v, (b v).mapMatrix m = y v) := by
  have hh (i j : Fin n) := h.glue (fun v => x v i j) (fun v => y v i j)
    (hy.mono fun _ hv => hv i j)
  choose m hm using hh
  exact ⟨Matrix.of m, fun v => Matrix.ext fun i j => (hm i j).1 v,
    fun v => Matrix.ext fun i j => (hm i j).2 v⟩

lemma gl_ae (h : Coordinates a b O) (g : GLn n A) :
    ∀ᶠ v in cofinite, ∃ k : GLn n (O v), gmap (O v).subtype k = gmap (b v) g := by
  have hv : ∀ᶠ v in cofinite, ∀ i j, b v (g.val i j) ∈ O v :=
    eventually_all.2 fun i => eventually_all.2 fun j => h.ae _
  have hi : ∀ᶠ v in cofinite, ∀ i j, b v (g.inv i j) ∈ O v :=
    eventually_all.2 fun i => eventually_all.2 fun j => h.ae _
  filter_upwards [hv, hi] with v hv hi
  exact lift_sub (gmap (b v) g) hv hi

lemma gl_glue (h : Coordinates a b O) (x : ∀ v, GLn n (K v)) (y : ∀ v, GLn n (L v))
    (hy : ∀ᶠ v in cofinite, ∃ k : GLn n (O v), gmap (O v).subtype k = y v) :
    ∃ g : GLn n A, (∀ v, gmap (a v) g = x v) ∧ (∀ v, gmap (b v) g = y v) := by
  have hv : ∀ᶠ v in cofinite, ∀ i j, (y v).val i j ∈ O v := by
    filter_upwards [hy] with v hv
    obtain ⟨k, hk⟩ := hv
    rw [← hk]
    exact fun i j => (k.val i j).property
  have hi : ∀ᶠ v in cofinite, ∀ i j, (y v).inv i j ∈ O v := by
    filter_upwards [hy] with v hv
    obtain ⟨k, hk⟩ := hv
    rw [← hk]
    exact fun i j => (k.inv i j).property
  obtain ⟨m, hma, hmb⟩ := mat_glue h (fun v => (x v).val) (fun v => (y v).val) hv
  obtain ⟨u, hua, hub⟩ := mat_glue h (fun v => (x v).inv) (fun v => (y v).inv) hi
  have hmu : m * u = 1 := mat_sep h
    (fun v => by rw [map_mul, map_one, hma, hua, Units.val_inv])
    (fun v => by rw [map_mul, map_one, hmb, hub, Units.val_inv])
  have hum : u * m = 1 := mat_sep h
    (fun v => by rw [map_mul, map_one, hma, hua, Units.inv_val])
    (fun v => by rw [map_mul, map_one, hmb, hub, Units.inv_val])
  exact ⟨⟨m, u, hmu, hum⟩, fun v => Units.ext (hma v), fun v => Units.ext (hmb v)⟩

lemma sym_glue (h : Coordinates a b O) (x : ∀ v, SymmetricUnit n (K v))
    (y : ∀ v, SymmetricUnit n (L v))
    (hy : ∀ᶠ v in cofinite, ∃ k : SymmetricUnit n (O v), smap (O v).subtype k = y v) :
    ∃ s : SymmetricUnit n A, (∀ v, smap (a v) s = x v) ∧ (∀ v, smap (b v) s = y v) := by
  have hy' : ∀ᶠ v in cofinite, ∃ k : GLn n (O v), gmap (O v).subtype k = (y v).val :=
    hy.mono fun v ⟨k, hk⟩ => ⟨k.val, congrArg Subtype.val hk⟩
  obtain ⟨g, ha, hb⟩ := gl_glue h (fun v => (x v).val) (fun v => (y v).val) hy'
  have hs : g.val.IsSymm := mat_sep h
    (fun v => by
      change (gmap (a v) g).val.transpose = (gmap (a v) g).val
      rw [ha]; exact (x v).property)
    (fun v => by
      change (gmap (b v) g).val.transpose = (gmap (b v) g).val
      rw [hb]; exact (y v).property)
  exact ⟨⟨g, hs⟩, fun v => Subtype.ext (ha v), fun v => Subtype.ext (hb v)⟩

abbrev finOrb (p : FinitePlaceData n L O) : FinitePlaceClasses n L O := Quot.mk _ p

lemma fin_eq_iff {p q : FinitePlaceData n L O} : finOrb p = finOrb q ↔
    p.val.1 = q.val.1 ∧ (∀ᶠ v in cofinite, p.val.2 v = q.val.2 v) := by
  let r : Setoid (FinitePlaceData n L O) :=
    ⟨fun p q => p.val.1 = q.val.1 ∧ (∀ᶠ v in cofinite, p.val.2 v = q.val.2 v),
      ⟨fun p => ⟨rfl, Eventually.of_forall fun _ => rfl⟩,
        fun h => ⟨h.1.symm, h.2.mono fun _ hv => hv.symm⟩,
        fun h k => ⟨h.1.trans k.1, (h.2.and k.2).mono fun _ h => h.1.trans h.2⟩⟩⟩
  exact ⟨fun h => Quotient.exact (s := r) h, fun h => @Quot.sound _ r.r p q h⟩

abbrev Data (n : ℕ) (K : I → Type*) [∀ v, CommRing (K v)]
    (L : J → Type*) [∀ v, CommRing (L v)] (O : ∀ v, Subring (L v)) :=
  (∀ v, Orbit n (K v)) × FinitePlaceData n L O

abbrev pack (d : Data n K L O) : (∀ v, Orbit n (K v)) × FinitePlaceClasses n L O :=
  (d.1, finOrb d.2)

def Matches (a : ∀ v, A →+* K v) (b : ∀ v, A →+* L v) (s : SymmetricUnit n A)
    (d : Data n K L O) : Prop :=
  (∀ v, orb (smap (a v) s) = d.1 v) ∧
  (∀ v, orb (smap (b v) s) = d.2.val.1 v) ∧
  (∀ᶠ v in cofinite, ∃ u : SymmetricUnit n (O v), orb u = d.2.val.2 v ∧
    smap (O v).subtype u = smap (b v) s)

lemma match_exists (h : Coordinates a b O) (s : SymmetricUnit n A) :
    ∃ d : Data n K L O, Matches a b s d := by
  have hp (v : J) : ∃ u : SymmetricUnit n (O v), True := ⟨⟨1, by simp⟩, trivial⟩
  have hq : ∀ᶠ v in cofinite, ∃ u : SymmetricUnit n (O v),
      True ∧ smap (O v).subtype u = smap (b v) s := by
    filter_upwards [gl_ae h s.val] with v hv
    obtain ⟨g, hg⟩ := hv
    have hs : (gmap (O v).subtype g).val.IsSymm := hg ▸ (smap (b v) s).property
    exact ⟨⟨g, symm_of_map _ Subtype.val_injective _ hs⟩, trivial, Subtype.ext hg⟩
  obtain ⟨u, _, hu⟩ := pick_ae _ _ hp hq
  let p : FinitePlaceData n L O := ⟨(fun v => orb (smap (b v) s), fun v => orb (u v)),
    hu.mono fun v hv => ⟨u v, rfl, (has_iff _ _ _).2 (congrArg orb hv)⟩⟩
  exact ⟨(fun v => orb (smap (a v) s), p), fun _ => rfl, fun _ => rfl,
    hu.mono fun v hv => ⟨u v, rfl, hv⟩⟩

lemma match_realized (h : Coordinates a b O) (d : Data n K L O) :
    ∃ s : SymmetricUnit n A, Matches a b s d := by
  have hx (v : I) : ∃ x : SymmetricUnit n (K v), orb x = d.1 v := Quot.exists_rep (d.1 v)
  have hy (v : J) : ∃ y : SymmetricUnit n (L v), orb y = d.2.val.1 v :=
    Quot.exists_rep (d.2.val.1 v)
  have hz : ∀ᶠ v in cofinite, ∃ y : SymmetricUnit n (L v), orb y = d.2.val.1 v ∧
      ∃ u : SymmetricUnit n (O v), orb u = d.2.val.2 v ∧ smap (O v).subtype u = y := by
    filter_upwards [d.2.property] with v hv
    obtain ⟨u, hu, he⟩ := hv
    exact ⟨smap (O v).subtype u, (has_iff _ _ _).1 he, u, hu, rfl⟩
  choose x hx using hx
  obtain ⟨y, hy, hz⟩ := pick_ae _ _ hy hz
  obtain ⟨s, hs, ht⟩ := sym_glue h x y (hz.mono fun _ ⟨u, _, hu⟩ => ⟨u, hu⟩)
  exact ⟨s, fun v => (congrArg orb (hs v)).trans (hx v),
    fun v => (congrArg orb (ht v)).trans (hy v),
    hz.mono fun v ⟨u, hu, he⟩ => ⟨u, hu, he.trans (ht v).symm⟩⟩

lemma match_compare (h : Coordinates a b O) {s t : SymmetricUnit n A}
    {c d : Data n K L O} (hs : Matches a b s c) (ht : Matches a b t d) :
    Congruent n s t ↔ pack c = pack d := by
  have ha (v : I) : Congruent n (smap (a v) s) (smap (a v) t) ↔ c.1 v = d.1 v := by
    rw [← quot_eq_congr, hs.1, ht.1]
  have hb (v : J) : Congruent n (smap (b v) s) (smap (b v) t) ↔
      c.2.val.1 v = d.2.val.1 v := by
    rw [← quot_eq_congr, hs.2.1, ht.2.1]
  constructor
  · rintro ⟨g, hg⟩
    have hA (v : I) := (mapped_act (a v) g s.val t.val).2 (congrArg (a v).mapMatrix hg)
    have hB (v : J) := (mapped_act (b v) g s.val t.val).2 (congrArg (b v).mapMatrix hg)
    refine Prod.ext (funext fun v => (ha v).1 ⟨gmap (a v) g, hA v⟩) (fin_eq_iff.2 ⟨?_, ?_⟩)
    · exact funext fun v => (hb v).1 ⟨gmap (b v) g, hB v⟩
    · filter_upwards [hs.2.2, ht.2.2, gl_ae h g] with v hsu htw hgk
      obtain ⟨u, hu, heu⟩ := hsu
      obtain ⟨w, hw, hew⟩ := htw
      obtain ⟨k, hk⟩ := hgk
      have h'u : gmap (O v).subtype u.val = gmap (b v) s.val := congrArg Subtype.val heu
      have h'w : gmap (O v).subtype w.val = gmap (b v) t.val := congrArg Subtype.val hew
      have hv := hB v
      rw [← hk, ← h'u, ← h'w] at hv
      exact hu.symm.trans ((quot_eq_congr.2 ⟨k, sub_acts hv⟩).trans hw)
  · intro he
    have hA (v : I) := (ha v).2 (congrFun (congrArg Prod.fst he) v)
    have hE := fin_eq_iff.1 (congrArg Prod.snd he)
    have hB (v : J) := (hb v).2 (congrFun hE.1 v)
    choose x hx using hA
    have hInt : ∀ᶠ v in cofinite, ∃ g : GLn n (L v),
        acts g (gmap (b v) s.val) (gmap (b v) t.val) ∧
        ∃ k : GLn n (O v), gmap (O v).subtype k = g := by
      filter_upwards [hs.2.2, ht.2.2, hE.2] with v hsu htw hEq
      obtain ⟨u, hu, heu⟩ := hsu
      obtain ⟨w, hw, hew⟩ := htw
      obtain ⟨k, hk⟩ := quot_eq_congr.1 (hu.trans (hEq.trans hw.symm))
      have hv := (mapped_act (O v).subtype k u.val w.val).2
        (congrArg (O v).subtype.mapMatrix hk)
      have h'u : gmap (O v).subtype u.val = gmap (b v) s.val := congrArg Subtype.val heu
      have h'w : gmap (O v).subtype w.val = gmap (b v) t.val := congrArg Subtype.val hew
      rw [h'u, h'w] at hv
      exact ⟨gmap (O v).subtype k, hv, k, rfl⟩
    have hB' (v : J) : ∃ g, acts g (gmap (b v) s.val) (gmap (b v) t.val) := hB v
    obtain ⟨y, hy, hy'⟩ := pick_ae _ _ hB' hInt
    obtain ⟨g, hga, hgb⟩ := gl_glue h x y hy'
    refine ⟨g, mat_sep h (fun v => (mapped_act (a v) g s.val t.val).1 ?_)
      (fun v => (mapped_act (b v) g s.val t.val).1 ?_)⟩
    · rw [hga]; exact hx v
    · rw [hgb]; exact hy v

lemma classify (n : ℕ) (h : Coordinates a b O) :
    Classifies n K L O (fun v => a v) (fun v => b v) := by
  choose c hc using (fun s : SymmetricUnit n A => match_exists h s)
  let f : Orbit n A → (∀ v, Orbit n (K v)) × FinitePlaceClasses n L O :=
    Quot.lift (fun s => pack (c s)) (fun s t hst => (match_compare h (hc s) (hc t)).1 hst)
  have hf (s : SymmetricUnit n A) : f (orb s) = pack (c s) := rfl
  have hi : Function.Injective f := by
    intro x y
    obtain ⟨s, rfl⟩ := Quot.exists_rep x
    obtain ⟨t, rfl⟩ := Quot.exists_rep y
    intro he
    change f (orb s) = f (orb t) at he
    rw [hf, hf] at he
    exact Quot.sound ((match_compare h (hc s) (hc t)).2 he)
  have hj : Function.Surjective f := by
    rintro ⟨i, j⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep j
    obtain ⟨s, hs⟩ := match_realized h (i, p)
    exact ⟨orb s, (hf s).trans ((match_compare h (hc s) hs).1 (congr_equiv.refl s))⟩
  refine ⟨Equiv.ofBijective f ⟨hi, hj⟩, ?_⟩
  intro s
  refine ⟨fun v => (has_iff _ _ _).2 ((hc s).1 v), (c s).2, rfl,
    fun v => (has_iff _ _ _).2 ((hc s).2.1 v), ?_⟩
  filter_upwards [(hc s).2.2] with v hv
  obtain ⟨t, ht, he⟩ := hv
  exact ⟨t, ht, fun i j => congrArg (fun u : SymmetricUnit n (L v) => u.val.val i j) he⟩

end

abbrev Ints (F : Type*) [Field F] [NumberField F] := NumberField.RingOfIntegers F
abbrev AC (F : Type*) [Field F] [NumberField F] := NumberField.AdeleRing (Ints F) F

lemma number_case (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    NumberFieldClassification n F := by
  let a (v : NumberField.InfinitePlace F) : AC F →+* v.Completion :=
    (Pi.evalRingHom _ v).comp (RingHom.fst _ _)
  let b (v : HeightOneSpectrum (Ints F)) : AC F →+* v.adicCompletion F :=
    (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (Ints F) => w.adicCompletion F) v).comp
      (RingHom.snd _ _)
  refine classify n (a := a) (b := b) ?_
  constructor
  · intro x y hx hy
    exact Prod.ext (funext hx) (Subtype.ext (funext hy))
  · intro x
    exact x.2.property
  · intro x y hy
    exact ⟨(x, ⟨y, hy⟩), fun _ => rfl, fun _ => rfl⟩

lemma function_case (F : Type*) [Field F] (n : ℕ) : FunctionFieldClassification n F := by
  let a (v : Empty) : FunctionAdeleRing F →+* ℚ := Empty.elim v
  let b (v : FunctionPlace F) : FunctionAdeleRing F →+* FunctionCompletion v :=
    RestrictedProduct.evalRingHom (FunctionCompletion (F := F)) v
  have ha : (fun v => (a v : FunctionAdeleRing F → ℚ)) = fun v => Empty.elim v :=
    funext fun v => Empty.elim v
  unfold FunctionFieldClassification
  rw [← ha]
  refine classify n (a := a) (b := b) ?_
  constructor
  · intro x y _ hy
    exact Subtype.ext (funext hy)
  · intro x
    exact x.property
  · intro x y hy
    exact ⟨RestrictedProduct.mk y hy, fun v => Empty.elim v, fun _ => rfl⟩
end OMA.S_mo_81436

open OMA.S_mo_81436 in
theorem OMA.solution : type_of% @OMA.S_mo_81436.main := by
  constructor
  · intro F _ _ n _
    exact number_case F n
  · intro k F _ _ _ _ _ n _
    exact function_case F n