import OMAStatements.S_mo_302509
open OMA.S_mo_302509

namespace FPProof

variable {R : Type} [Ring R]
variable {A B C P Q : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

def kerMap (p : A →ₗ[R] B) (q : C →ₗ[R] P) (u : A →ₗ[R] C)
    (h : ∀ x, p x = 0 → q (u x) = 0) : p.ker →ₗ[R] q.ker :=
  (u.comp p.ker.subtype).codRestrict q.ker
    (fun x => LinearMap.mem_ker.mpr (h x (LinearMap.mem_ker.mp x.property)))

@[simp] lemma kerMap_val (p : A →ₗ[R] B) (q : C →ₗ[R] P) (u : A →ₗ[R] C)
    (h : ∀ x, p x = 0 → q (u x) = 0) (x : p.ker) :
    (kerMap p q u h x : C) = u x := rfl

lemma kerMap_inj (p : A →ₗ[R] B) (q : C →ₗ[R] P) (u : A →ₗ[R] C)
    (h : ∀ x, p x = 0 → q (u x) = 0) (hu : Function.Injective u) :
    Function.Injective (kerMap p q u h) :=
  fun _ _ e => Subtype.ext (hu (congrArg Subtype.val e))

lemma kerEquiv (p : A →ₗ[R] B) (q : C →ₗ[R] P) (e : A ≃ₗ[R] C)
    (h : ∀ x, p x = 0 ↔ q (e x) = 0) : Nonempty (p.ker ≃ₗ[R] q.ker) :=
  ⟨LinearEquiv.ofBijective (kerMap p q e.toLinearMap (fun x => (h x).mp))
    ⟨kerMap_inj _ _ _ _ e.injective, fun y =>
      ⟨⟨e.symm y, (h _).mpr (by simp [LinearMap.mem_ker.mp y.property])⟩,
        Subtype.ext (e.apply_symm_apply y)⟩⟩⟩

lemma fpEquiv (n : ℕ) (e : A ≃ₗ[R] B) (h : IsFP R n A) : IsFP R n B := by
  cases n with
  | zero =>
    obtain ⟨P, _, _, hF, hP, p, hp⟩ := h
    exact ⟨P, ‹_›, ‹_›, hF, hP, e.toLinearMap.comp p, e.surjective.comp hp⟩
  | succ n =>
    obtain ⟨P, _, _, hF, hP, p, hp, hk⟩ := h
    refine ⟨P, ‹_›, ‹_›, hF, hP, e.toLinearMap.comp p, e.surjective.comp hp, ?_⟩
    rwa [LinearMap.ker_comp_of_ker_eq_bot p (LinearMap.ker_eq_bot.mpr e.injective)]

lemma fpZero : IsFP R 0 A ↔ Module.Finite R A := by
  constructor
  · rintro ⟨P, _, _, hF, _, p, hp⟩
    exact Module.Finite.of_surjective p hp
  · intro h
    obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
    exact ⟨Fin k →₀ R, inferInstance, inferInstance, inferInstance, inferInstance,
      Finsupp.linearCombination R v,
      LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination (R := R)).trans hv)⟩

lemma fpDown {n m : ℕ} (hm : m ≤ n) (h : IsFP R n A) : IsFP R m A := by
  induction n generalizing m A with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    obtain ⟨P, _, _, hF, hP, p, hp, hk⟩ := h
    cases m with
    | zero => exact ⟨P, ‹_›, ‹_›, hF, hP, p, hp⟩
    | succ m => exact ⟨P, ‹_›, ‹_›, hF, hP, p, hp, ih (by omega) hk⟩

lemma exactEquiv (i : A →ₗ[R] B) (g : B →ₗ[R] C) (hi : Function.Injective i)
    (he : i.range = g.ker) : Nonempty (A ≃ₗ[R] g.ker) :=
  ⟨(LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he)⟩

lemma splitEquiv (i : A →ₗ[R] B) (g : B →ₗ[R] C) (hi : Function.Injective i)
    (hg : Function.Surjective g) (he : i.range = g.ker) [Module.Projective R C] :
    Nonempty ((A × C) ≃ₗ[R] B) := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  have hs' (z : C) : g (s z) = z := LinearMap.congr_fun hs z
  have hz (x : A) : g (i x) = 0 :=
    LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self i x)
  refine ⟨LinearEquiv.ofBijective (i.coprod s) ⟨?_, ?_⟩⟩
  · intro x y h
    change i x.1 + s x.2 = i y.1 + s y.2 at h
    have h₂ : x.2 = y.2 := by simpa [hz, hs'] using congrArg g h
    exact Prod.ext (hi (add_right_cancel (by simpa only [h₂] using h))) h₂
  · intro y
    have hy : y - s (g y) ∈ i.range := by
      rw [he, LinearMap.mem_ker, map_sub, hs', sub_self]
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
    exact ⟨(x, g y), by simp [hx]⟩

def compIncl (p : P →ₗ[R] B) (g : B →ₗ[R] C) : p.ker →ₗ[R] (g.comp p).ker :=
  kerMap p (g.comp p) LinearMap.id (by intro x hx; simp [hx])

def compProj (p : P →ₗ[R] B) (g : B →ₗ[R] C) : (g.comp p).ker →ₗ[R] g.ker :=
  kerMap (g.comp p) g p (fun _ hx => hx)

lemma compIncl_inj (p : P →ₗ[R] B) (g : B →ₗ[R] C) :
    Function.Injective (compIncl p g) :=
  kerMap_inj _ _ _ _ fun _ _ h => h

lemma compProj_surj (p : P →ₗ[R] B) (g : B →ₗ[R] C) (hp : Function.Surjective p) :
    Function.Surjective (compProj p g) := by
  intro y
  obtain ⟨x, hx⟩ := hp (y : B)
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, hx]
  exact LinearMap.mem_ker.mp y.property

lemma comp_exact (p : P →ₗ[R] B) (g : B →ₗ[R] C) :
    (compIncl p g).range = (compProj p g).ker := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.mp y.property)
  · intro hx
    exact ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, Subtype.ext rfl⟩

lemma fstKer : Nonempty (P ≃ₗ[R] (LinearMap.fst R A P).ker) := by
  apply exactEquiv (LinearMap.inr R A P) (LinearMap.fst R A P)
  · intro x y h
    exact congrArg Prod.snd h
  · ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, (0, y) = x) ↔ x.1 = 0
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.fst h).symm,
      fun h => ⟨x.2, Prod.ext h.symm rfl⟩⟩

lemma prodIdKer (p : Q →ₗ[R] A) :
    Nonempty ((p.prodMap (LinearMap.id : P →ₗ[R] P)).ker ≃ₗ[R] p.ker) := by
  let l := p.prodMap (LinearMap.id : P →ₗ[R] P)
  have hl (x : Q × P) (hx : l x = 0) : p x.1 = 0 := congrArg Prod.fst hx
  refine ⟨LinearEquiv.ofBijective (kerMap l p (LinearMap.fst R Q P) hl) ⟨?_, ?_⟩⟩
  · intro x y h
    have hz (z : l.ker) : (z : Q × P).2 = 0 :=
      congrArg Prod.snd (LinearMap.mem_ker.mp z.property)
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) ((hz x).trans (hz y).symm))
  · intro x
    refine ⟨⟨(x, 0), ?_⟩, Subtype.ext rfl⟩
    exact LinearMap.mem_ker.mpr (Prod.ext (LinearMap.mem_ker.mp x.property) rfl)

lemma fpStable (n : ℕ) [Module.Finite R P] [Module.Projective R P] :
    IsFP R n (A × P) ↔ IsFP R n A := by
  induction n generalizing A with
  | zero =>
    rw [fpZero, fpZero]
    constructor
    · intro h
      exact Module.Finite.of_surjective (LinearMap.fst R A P) (fun x => ⟨(x, 0), rfl⟩)
    · intro h
      infer_instance
  | succ n ih =>
    constructor
    · rintro ⟨Q, _, _, hF, hP, q, hq, hk⟩
      let g := LinearMap.fst R A P
      obtain ⟨e⟩ := fstKer (R := R) (A := A) (P := P)
      have : Module.Projective R g.ker := Module.Projective.of_equiv e
      obtain ⟨d⟩ := splitEquiv (compIncl q g) (compProj q g) (compIncl_inj q g)
        (compProj_surj q g hq) (comp_exact q g)
      refine ⟨Q, ‹_›, ‹_›, hF, hP, g.comp q, ?_, ?_⟩
      · exact (show Function.Surjective g from fun x => ⟨(x, 0), rfl⟩).comp hq
      · exact fpEquiv n ((LinearEquiv.prodCongr (LinearEquiv.refl R _) e).trans d)
          (ih.mpr hk)
    · rintro ⟨Q, _, _, hF, hP, q, hq, hk⟩
      obtain ⟨e⟩ := prodIdKer (P := P) q
      refine ⟨Q × P, inferInstance, inferInstance, inferInstance, inferInstance,
        q.prodMap (LinearMap.id : P →ₗ[R] P), ?_, fpEquiv n e.symm hk⟩
      exact hq.prodMap Function.surjective_id

lemma coprodKer (p : P →ₗ[R] A) (q : Q →ₗ[R] A)
    (hp : Function.Surjective p) [Module.Projective R Q] :
    Nonempty ((p.ker × Q) ≃ₗ[R] (p.coprod q).ker) := by
  let l := p.coprod q
  let i := kerMap p l (LinearMap.inl R P Q) (by intro x hx; simp [l, hx])
  let g := (LinearMap.snd R P Q).comp l.ker.subtype
  apply splitEquiv i g (kerMap_inj _ _ _ _ (fun x y h => congrArg Prod.fst h))
  · intro y
    obtain ⟨x, hx⟩ := hp (-q y)
    exact ⟨⟨(x, y), LinearMap.mem_ker.mpr (by simp [l, hx])⟩, rfl⟩
  · ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      change (x : P × Q).2 = 0 at hx
      have hk := LinearMap.mem_ker.mp x.property
      change p (x : P × Q).1 + q (x : P × Q).2 = 0 at hk
      rw [hx, map_zero, add_zero] at hk
      exact ⟨⟨_, LinearMap.mem_ker.mpr hk⟩, Subtype.ext (Prod.ext rfl hx.symm)⟩

lemma fpKernel (n : ℕ) (p : P →ₗ[R] A) (hp : Function.Surjective p)
    [Module.Finite R P] [Module.Projective R P] (h : IsFP R (n + 1) A) :
    IsFP R n p.ker := by
  obtain ⟨Q, _, _, hF, hP, q, hq, hk⟩ := h
  obtain ⟨e⟩ := coprodKer p q hp
  obtain ⟨d⟩ := coprodKer q p hq
  obtain ⟨c⟩ := kerEquiv (q.coprod p) (p.coprod q) (LinearEquiv.prodComm R Q P)
    (by intro x; simp [add_comm])
  exact (fpStable n).mp (fpEquiv n (d.trans (c.trans e.symm)) ((fpStable n).mpr hk))

structure SES (i : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop where
  inj : Function.Injective i
  surj : Function.Surjective g
  exactness : i.range = g.ker

lemma compSES (p : P →ₗ[R] B) (g : B →ₗ[R] C) (hp : Function.Surjective p) :
    SES (compIncl p g) (compProj p g) :=
  ⟨compIncl_inj p g, compProj_surj p g hp, comp_exact p g⟩

lemma horseshoe (i : A →ₗ[R] B) (g : B →ₗ[R] C) (s : SES i g)
    (p : P →ₗ[R] A) (q : Q →ₗ[R] C) (hp : Function.Surjective p)
    (hq : Function.Surjective q) [Module.Projective R Q] :
    ∃ h : P × Q →ₗ[R] B, Function.Surjective h ∧
      ∃ (j : p.ker →ₗ[R] h.ker) (k : h.ker →ₗ[R] q.ker), SES j k := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g q s.surj
  have hl' (x : Q) : g (l x) = q x := LinearMap.congr_fun hl x
  have hz (x : A) : g (i x) = 0 :=
    LinearMap.mem_ker.mp (s.exactness ▸ LinearMap.mem_range_self i x)
  let h := (i.comp p).coprod l
  have hh (x : P × Q) : g (h x) = q x.2 := by
    simp [h, hz, hl']
  refine ⟨h, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz'⟩ := hq (g y)
    have hy : y - l z ∈ i.range := by
      rw [s.exactness, LinearMap.mem_ker, map_sub, hl', hz', sub_self]
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
    obtain ⟨x, hx⟩ := hp a
    exact ⟨(x, z), by simp [h, hx, ha]⟩
  · let j := kerMap p h (LinearMap.inl R P Q) (by intro x hx; simp [h, hx])
    let k := kerMap h q (LinearMap.snd R P Q) (by
      intro x hx
      change q x.2 = 0
      rw [← hh x, hx, map_zero])
    refine ⟨j, k, kerMap_inj _ _ _ _ (fun x y e => congrArg Prod.fst e), ?_, ?_⟩
    · intro z
      have hy : -l z ∈ i.range := by
        rw [s.exactness, LinearMap.mem_ker, map_neg, hl', LinearMap.mem_ker.mp z.property,
          neg_zero]
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
      obtain ⟨x, hx⟩ := hp a
      exact ⟨⟨(x, z), LinearMap.mem_ker.mpr (by simp [h, hx, ha])⟩, Subtype.ext rfl⟩
    · ext x
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, rfl⟩
        rfl
      · intro hx
        have hx' : (x : P × Q).2 = 0 := congrArg Subtype.val hx
        have hzero := LinearMap.mem_ker.mp x.property
        change i (p (x : P × Q).1) + l (x : P × Q).2 = 0 at hzero
        rw [hx', map_zero, add_zero, ← map_zero i] at hzero
        exact ⟨⟨_, LinearMap.mem_ker.mpr (s.inj hzero)⟩,
          Subtype.ext (Prod.ext rfl hx'.symm)⟩

def KernelAt (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {g : B →ₗ[R] C},
    SES i g → IsFP R n B → IsFP R (n + 1) C → IsFP R n A

def ExtensionAt (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {g : B →ₗ[R] C},
    SES i g → IsFP R n A → IsFP R n C → IsFP R n B

def QuotientAt (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {g : B →ₗ[R] C},
    SES i g → IsFP R (n - 1) A → IsFP R n B → IsFP R n C

set_option maxHeartbeats 1000000 in
lemma allRules (n : ℕ) : KernelAt R n ∧ ExtensionAt R n ∧ QuotientAt R n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro A B C _ _ _ _ _ _ i g s hB hC
      obtain ⟨P, _, _, hF, hP, p, hp⟩ := hB
      obtain ⟨e⟩ := exactEquiv i g s.inj s.exactness
      have hk := fpKernel 0 (g.comp p) (s.surj.comp hp) hC
      have hfin := fpZero.mp hk
      exact fpEquiv 0 e.symm (fpZero.mpr
        (Module.Finite.of_surjective (compProj p g) (compProj_surj p g hp)))
    · intro A B C _ _ _ _ _ _ i g s hA hC
      obtain ⟨P, _, _, hF, hP, p, hp⟩ := hA
      obtain ⟨Q, _, _, hF', hP', q, hq⟩ := hC
      obtain ⟨h, hh, _⟩ := horseshoe i g s p q hp hq
      exact ⟨P × Q, inferInstance, inferInstance, inferInstance, inferInstance, h, hh⟩
    · intro A B C _ _ _ _ _ _ i g s _ hB
      obtain ⟨P, _, _, hF, hP, p, hp⟩ := hB
      exact ⟨P, ‹_›, ‹_›, hF, hP, g.comp p, s.surj.comp hp⟩
  | succ n ih =>
    have extend : ExtensionAt R n := ih.2.1
    have quotient : QuotientAt R (n + 1) := by
      intro A B C _ _ _ _ _ _ i g s hA hB
      obtain ⟨P, _, _, hF, hP, p, hp, hk⟩ := hB
      obtain ⟨e⟩ := exactEquiv i g s.inj s.exactness
      have hk' : IsFP R n (g.comp p).ker :=
        extend (i := compIncl p g) (g := compProj p g) (compSES p g hp) hk (fpEquiv n e hA)
      exact ⟨P, ‹_›, ‹_›, hF, hP, g.comp p, s.surj.comp hp, hk'⟩
    refine ⟨?_, ?_, quotient⟩
    · intro A B C _ _ _ _ _ _ i g s hB hC
      obtain ⟨P, _, _, hF, hP, p, hp, hk⟩ := hB
      obtain ⟨e⟩ := exactEquiv i g s.inj s.exactness
      exact fpEquiv (n + 1) e.symm
        (quotient (i := compIncl p g) (g := compProj p g) (compSES p g hp) hk
          (fpKernel (n + 1) (g.comp p) (s.surj.comp hp) hC))
    · intro A B C _ _ _ _ _ _ i g s hA hC
      obtain ⟨P, _, _, hF, hP, p, hp, hk⟩ := hA
      obtain ⟨Q, _, _, hF', hP', q, hq, hk'⟩ := hC
      obtain ⟨h, hh, j, k, hs⟩ := horseshoe i g s p q hp hq
      exact ⟨P × Q, inferInstance, inferInstance, inferInstance, inferInstance, h, hh,
        extend hs hk hk'⟩

end FPProof

theorem OMA.solution : type_of% @OMA.S_mo_302509.main := by
  intro R _ A B C _ _ _ _ _ _ i g hi hg he
  let s : FPProof.SES i g := ⟨hi, hg, he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n m hB hC
    exact (FPProof.allRules (min n m)).1 s
      (FPProof.fpDown (Nat.min_le_left n m) hB)
      (FPProof.fpDown (Nat.succ_le_succ (Nat.min_le_right n m)) hC)
  · intro n m hA hC
    exact (FPProof.allRules (min n m)).2.1 s
      (FPProof.fpDown (Nat.min_le_left n m) hA)
      (FPProof.fpDown (Nat.min_le_right n m) hC)
  · intro n m hA hB
    exact (FPProof.allRules (min (n + 1) m)).2.2 s
      (FPProof.fpDown (by have := Nat.min_le_left (n + 1) m; omega) hA)
      (FPProof.fpDown (Nat.min_le_right (n + 1) m) hB)
