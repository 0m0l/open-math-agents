import OMAStatements.S_mo_447197
import Mathlib

open OMA.S_mo_447197

private lemma cech_les_deg1 {I : Type} {A B C : CechData I} (S : CechSES A B C) :
    (∀ x : H1 A, mapH1 S.ι x = 0 ↔
      ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧
        ∃ z : Z1 A, x = QuotientAddGroup.mk' (B1 A) z ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) ∧
    (∀ y : H1 B, mapH1 S.π y = 0 ↔ ∃ x : H1 A, mapH1 S.ι x = y) ∧
    ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → ∀ y : H1 B, ∃ x : H1 A, mapH1 S.ι x = y) ∧
    ((∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) →
      (∀ z : Z1 A, ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧
        ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) → ∀ y : H1 B, y = 0) := by
  have h1 : ∀ x : H1 A, mapH1 S.ι x = 0 ↔
      ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧
        ∃ z : Z1 A, x = QuotientAddGroup.mk' (B1 A) z ∧ ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    constructor
    · intro hx
      have hmem : mapZ1 S.ι z ∈ B1 B := (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨b, hb⟩ := hmem
      have hc0 : d0 C (fun i => S.π.m0 i (b i)) = 0 := by
        funext i j
        have hbij : d0 B b i j = S.ι.m1 i j (z.1 i j) := congrFun (congrFun hb i) j
        change C.r11 i j (S.π.m0 j (b j)) - C.r10 i j (S.π.m0 i (b i)) = 0
        rw [← S.π.comm11, ← S.π.comm10, ← map_sub]
        change S.π.m1 i j (d0 B b i j) = 0
        rw [hbij]
        exact (S.ex1 i j _).mpr ⟨z.1 i j, rfl⟩
      exact ⟨⟨fun i => S.π.m0 i (b i), hc0⟩, b, fun _ => rfl, z, rfl,
        fun i j => (congrFun (congrFun hb i) j).symm⟩
    · rintro ⟨c, b, hbc, z', hzz', hbd⟩
      rw [hzz']
      change QuotientAddGroup.mk' (B1 B) (mapZ1 S.ι z') = 0
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨b, funext fun i => funext fun j => (hbd i j).symm⟩
  have h2 : ∀ y : H1 B, mapH1 S.π y = 0 ↔ ∃ x : H1 A, mapH1 S.ι x = y := by
    intro y
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    constructor
    · intro hy
      have hmem : mapZ1 S.π w ∈ B1 C := (QuotientAddGroup.eq_zero_iff (mapZ1 S.π w)).mp hy
      obtain ⟨c0, hc0⟩ := hmem
      choose b0 hb0 using fun i => S.π0_surj i (c0 i)
      let w' : C1All B := w.1 - d0 B b0
      have hw'_ker : ∀ i j, S.π.m1 i j (w' i j) = 0 := by
        intro i j
        have hcij : d0 C c0 i j = S.π.m1 i j (w.1 i j) := congrFun (congrFun hc0 i) j
        change S.π.m1 i j (w.1 i j - d0 B b0 i j) = 0
        rw [map_sub]
        have hd : S.π.m1 i j (d0 B b0 i j) = d0 C c0 i j := by
          change S.π.m1 i j (B.r11 i j (b0 j) - B.r10 i j (b0 i)) =
            C.r11 i j (c0 j) - C.r10 i j (c0 i)
          rw [map_sub, S.π.comm11, S.π.comm10, hb0 j, hb0 i]
        rw [hd, hcij, sub_self]
      choose a1 ha1 using fun i j => (S.ex1 i j (w' i j)).mp (hw'_ker i j)
      have ha1_z1 : (a1 : C1All A) ∈ Z1 A := by
        funext i j k
        apply S.ι2_inj i j k
        change S.ι.m2 i j k (d1 A a1 i j k) = S.ι.m2 i j k 0
        rw [map_zero]
        change S.ι.m2 i j k (A.r20 i j k (a1 j k) - A.r21 i j k (a1 i k) +
          A.r22 i j k (a1 i j)) = 0
        rw [map_add, map_sub, S.ι.comm20, S.ι.comm21, S.ι.comm22, ha1 j k, ha1 i k, ha1 i j]
        have hw1 : d1 B w.1 i j k = 0 := congrFun (congrFun (congrFun w.2 i) j) k
        have hw2 : d1 B (d0 B b0) i j k = 0 := B.dd0 i j k b0
        have hsub : d1 B w' = d1 B w.1 - d1 B (d0 B b0) := map_sub (d1 B) w.1 (d0 B b0)
        have h := congrFun (congrFun (congrFun hsub i) j) k
        change d1 B w' i j k = 0
        rw [h]; change d1 B w.1 i j k - d1 B (d0 B b0) i j k = 0
        rw [hw1, hw2, sub_self]
      refine ⟨QuotientAddGroup.mk' (B1 A) ⟨a1, ha1_z1⟩, ?_⟩
      change QuotientAddGroup.mk' (B1 B) (mapZ1 S.ι ⟨a1, ha1_z1⟩) = QuotientAddGroup.mk' (B1 B) w
      apply QuotientAddGroup.eq.mpr
      refine ⟨b0, ?_⟩
      funext i j
      have hι : S.ι.m1 i j (a1 i j) = w.1 i j - d0 B b0 i j := ha1 i j
      change d0 B b0 i j = -S.ι.m1 i j (a1 i j) + w.1 i j
      rw [hι]; abel
    · rintro ⟨x, hx⟩; rw [← hx]
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      change QuotientAddGroup.mk' (B1 C) (mapZ1 S.π (mapZ1 S.ι z)) = 0
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨0, ?_⟩
      funext i j
      rw [map_zero]
      exact ((S.ex1 i j _).mpr ⟨z.1 i j, rfl⟩).symm
  have h3 : (∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) → ∀ y : H1 B, ∃ x : H1 A, mapH1 S.ι x = y := by
    intro hH1C y
    apply (h2 y).mp
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (mapH1 S.π y)
    rw [← hz]; exact (QuotientAddGroup.eq_zero_iff _).mpr (hH1C z)
  have h4 : (∀ z : Z1 C, ∃ a : C0All C, d0 C a = z.1) →
      (∀ z : Z1 A, ∃ c : Z0 C, ∃ b : C0All B, (∀ i, S.π.m0 i (b i) = c.1 i) ∧
        ∀ i j, S.ι.m1 i j (z.1 i j) = d0 B b i j) → ∀ y : H1 B, y = 0 := by
    intro hH1C hsurj y
    obtain ⟨x, rfl⟩ := h3 hH1C y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨c, b, hbc, hbd⟩ := hsurj z
    exact (h1 (QuotientAddGroup.mk' (B1 A) z)).mpr ⟨c, b, hbc, z, rfl, hbd⟩
  exact ⟨h1, h2, h3, h4⟩

private lemma flasque_vanishing {I P : Type} (U : I → Set P) (G : P → Type)
    [∀ x, AddCommGroup (G x)] (hcov : ∀ x : P, ∃ i : I, x ∈ U i) :
    (∀ z : Z1 (flasqueData U G), ∃ a : C0All (flasqueData U G),
      d0 (flasqueData U G) a = z.1) ∧
    (∀ y : H1 (flasqueData U G), y = 0) ∧
    (∀ w : ∀ i j k, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j ∧ y ∈ U k }, G x.1,
      (∀ i j k l (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l),
        w j k l ⟨x, hj, hk, hl⟩ - w i k l ⟨x, hi, hk, hl⟩ +
        w i j l ⟨x, hi, hj, hl⟩ - w i j k ⟨x, hi, hj, hk⟩ = 0) →
      ∃ b : ∀ i j, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j }, G x.1,
        ∀ i j k (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
          b j k ⟨x, hj, hk⟩ - b i k ⟨x, hi, hk⟩ + b i j ⟨x, hi, hj⟩ = w i j k ⟨x, hi, hj, hk⟩) := by
  choose idx hidx using hcov
  have hZ1 : ∀ z : Z1 (flasqueData U G), ∃ a : C0All (flasqueData U G),
      d0 (flasqueData U G) a = z.1 := by
    intro z
    refine ⟨fun i x => z.1 (idx x.1) i ⟨x.1, hidx x.1, x.2⟩, ?_⟩
    funext i j x
    have hz := congrFun (congrFun (congrFun (congrFun z.2 (idx x.1)) i) j)
      ⟨x.1, hidx x.1, x.2.1, x.2.2⟩
    change z.1 (idx x.1) j ⟨x.1, hidx x.1, x.2.2⟩ - z.1 (idx x.1) i ⟨x.1, hidx x.1, x.2.1⟩ =
      z.1 i j x
    change z.1 i j x - z.1 (idx x.1) j ⟨x.1, hidx x.1, x.2.2⟩ +
      z.1 (idx x.1) i ⟨x.1, hidx x.1, x.2.1⟩ = 0 at hz
    apply eq_of_sub_eq_zero
    calc z.1 (idx x.1) j ⟨x.1, hidx x.1, x.2.2⟩ - z.1 (idx x.1) i ⟨x.1, hidx x.1, x.2.1⟩ -
          z.1 i j x
        = -(z.1 i j x - z.1 (idx x.1) j ⟨x.1, hidx x.1, x.2.2⟩ +
          z.1 (idx x.1) i ⟨x.1, hidx x.1, x.2.1⟩) := by abel
      _ = 0 := by rw [hz, neg_zero]
  have hH1 : ∀ y : H1 (flasqueData U G), y = 0 := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hZ1 z)
  have hH2 : ∀ w : ∀ i j k, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j ∧ y ∈ U k }, G x.1,
      (∀ i j k l (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l),
        w j k l ⟨x, hj, hk, hl⟩ - w i k l ⟨x, hi, hk, hl⟩ +
        w i j l ⟨x, hi, hj, hl⟩ - w i j k ⟨x, hi, hj, hk⟩ = 0) →
      ∃ b : ∀ i j, ∀ x : { y : P // y ∈ U i ∧ y ∈ U j }, G x.1,
        ∀ i j k (x : P) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
          b j k ⟨x, hj, hk⟩ - b i k ⟨x, hi, hk⟩ + b i j ⟨x, hi, hj⟩ = w i j k ⟨x, hi, hj, hk⟩ := by
    intro w hw
    refine ⟨fun i j x => w (idx x.1) i j ⟨x.1, hidx x.1, x.2.1, x.2.2⟩, ?_⟩
    intro i j k x hi hj hk
    have h4 := hw (idx x) i j k x (hidx x) hi hj hk
    apply eq_of_sub_eq_zero
    calc w (idx x) j k ⟨x, hidx x, hj, hk⟩ - w (idx x) i k ⟨x, hidx x, hi, hk⟩ +
          w (idx x) i j ⟨x, hidx x, hi, hj⟩ - w i j k ⟨x, hi, hj, hk⟩
        = -(w i j k ⟨x, hi, hj, hk⟩ - w (idx x) j k ⟨x, hidx x, hj, hk⟩ +
          w (idx x) i k ⟨x, hidx x, hi, hk⟩ - w (idx x) i j ⟨x, hidx x, hi, hj⟩) := by abel
      _ = 0 := by rw [h4, neg_zero]
  exact ⟨hZ1, hH1, hH2⟩

private lemma hopf_s1_witness :
    ∃ (S : CechSES triCoverS1 triCoverS1 (zeroData (Fin 3))),
      (∀ y : H1 (zeroData (Fin 3)), y = 0) ∧
      (∀ c : Z0 (zeroData (Fin 3)), c = 0) ∧
      Nonempty (H1 triCoverS1 ≃+ ℤ) ∧
      (∃ y : H1 triCoverS1, y ≠ 0) := by
  let idH : CechHom triCoverS1 triCoverS1 :=
    { m0 := fun _ => AddMonoidHom.id ℤ
      m1 := fun _ _ => AddMonoidHom.id ℤ
      m2 := fun _ _ _ => AddMonoidHom.id _
      comm10 := fun _ _ _ => rfl
      comm11 := fun _ _ _ => rfl
      comm20 := fun _ _ _ _ => rfl
      comm21 := fun _ _ _ _ => rfl
      comm22 := fun _ _ _ _ => rfl }
  let zH : CechHom triCoverS1 (zeroData (Fin 3)) :=
    { m0 := fun _ => 0
      m1 := fun _ _ => 0
      m2 := fun _ _ _ => 0
      comm10 := fun _ _ _ => rfl
      comm11 := fun _ _ _ => rfl
      comm20 := fun _ _ _ _ => rfl
      comm21 := fun _ _ _ _ => rfl
      comm22 := fun _ _ _ _ => rfl }
  let S : CechSES triCoverS1 triCoverS1 (zeroData (Fin 3)) :=
    { ι := idH
      π := zH
      ι0_inj := fun _ => Function.injective_id
      ι1_inj := fun _ _ => Function.injective_id
      ι2_inj := fun _ _ _ => Function.injective_id
      π0_surj := fun _ _ => ⟨0, rfl⟩
      π1_surj := fun _ _ _ => ⟨0, rfl⟩
      ex0 := fun _ y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
      ex1 := fun _ _ y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
      ex2 := fun _ _ _ y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩ }
  let toZ {i j : Fin 3} (x : triCoverS1.C1 i j) : ℤ := x
  have hz_skew : ∀ (z : Z1 triCoverS1) (i j : Fin 3),
      toZ (z.1 i i) = 0 ∧ toZ (z.1 j i) = -toZ (z.1 i j) := by
    intro z i j
    have hdiag : toZ (z.1 i i) = 0 := by
      have h := congrFun (congrFun (congrFun (congrFun z.2 i) i) i) (PLift.up (Or.inl rfl))
      have h' : toZ (z.1 i i) - toZ (z.1 i i) + toZ (z.1 i i) = 0 := h
      omega
    have hsk : toZ (z.1 j i) = -toZ (z.1 i j) := by
      have h := congrFun (congrFun (congrFun (congrFun z.2 i) j) i) (PLift.up (Or.inr (Or.inr rfl)))
      have h' : toZ (z.1 j i) - toZ (z.1 i i) + toZ (z.1 i j) = 0 := h
      omega
    exact ⟨hdiag, hsk⟩
  let raw : Z1 triCoverS1 →+ ℤ :=
    { toFun := fun z => toZ (z.1 0 1) + toZ (z.1 1 2) + toZ (z.1 2 0)
      map_zero' := rfl
      map_add' := fun a b => by
        change (toZ (a.1 0 1) + toZ (b.1 0 1)) + (toZ (a.1 1 2) + toZ (b.1 1 2)) +
          (toZ (a.1 2 0) + toZ (b.1 2 0)) =
          (toZ (a.1 0 1) + toZ (a.1 1 2) + toZ (a.1 2 0)) +
          (toZ (b.1 0 1) + toZ (b.1 1 2) + toZ (b.1 2 0))
        abel }
  let φ : H1 triCoverS1 →+ ℤ :=
    QuotientAddGroup.lift (B1 triCoverS1) raw (by
      rintro z ⟨a, ha⟩
      let aZ : Fin 3 → ℤ := fun i => a i
      have h01 : aZ 1 - aZ 0 = toZ (z.1 0 1) := congrFun (congrFun ha 0) 1
      have h12 : aZ 2 - aZ 1 = toZ (z.1 1 2) := congrFun (congrFun ha 1) 2
      have h20 : aZ 0 - aZ 2 = toZ (z.1 2 0) := congrFun (congrFun ha 2) 0
      change toZ (z.1 0 1) + toZ (z.1 1 2) + toZ (z.1 2 0) = 0
      omega)
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      rw [← sub_eq_zero] at hxy ⊢
      rw [← map_sub] at hxy
      obtain ⟨z, hz_eq⟩ := QuotientAddGroup.mk_surjective (x - y)
      rw [← hz_eq] at hxy ⊢
      have hsum0 : toZ (z.1 0 1) + toZ (z.1 1 2) + toZ (z.1 2 0) = 0 := hxy
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      let a : Fin 3 → ℤ := fun i => match i with | 0 => 0 | 1 => toZ (z.1 0 1) | 2 => -toZ (z.1 2 0)
      refine ⟨a, ?_⟩
      funext i j
      have h00 := (hz_skew z 0 0).1
      have h11 := (hz_skew z 1 1).1
      have h22 := (hz_skew z 2 2).1
      have h10 := (hz_skew z 0 1).2
      have h21 := (hz_skew z 1 2).2
      have h02 := (hz_skew z 2 0).2
      have hd0a : ∀ u v : Fin 3, d0 triCoverS1 a u v = a v - a u := fun _ _ => rfl
      rw [hd0a]
      change a j - a i = toZ (z.1 i j)
      fin_cases i <;> fin_cases j <;> dsimp only [a, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · intro n
      let f : C1All triCoverS1 := fun i j =>
        (if i = 0 ∧ j = 1 then n else if i = 1 ∧ j = 0 then -n else 0 : ℤ)
      have hf_z1 : f ∈ Z1 triCoverS1 := by
        funext i j k h
        change toZ (f j k) - toZ (f i k) + toZ (f i j) = 0
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | (simp [f, toZ]; done) | (rcases h.down with h | h | h <;> simp at h)
      refine ⟨QuotientAddGroup.mk' (B1 triCoverS1) ⟨f, hf_z1⟩, ?_⟩
      change toZ (f 0 1) + toZ (f 1 2) + toZ (f 2 0) = n
      simp [f, toZ]
  let e : H1 triCoverS1 ≃+ ℤ := AddEquiv.ofBijective φ hφ_bij
  refine ⟨S, ?_, ?_, ⟨e⟩, ⟨e.symm 1, fun h => by
    have := congrArg e h; simp at this⟩⟩
  · intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨0, funext fun _ => funext fun _ => rfl⟩
  · intro c
    apply Subtype.ext; funext _; rfl

theorem OMA.solution : type_of% @OMA.S_mo_447197.main := by
  refine ⟨fun S => cech_les_deg1 S, fun U G _ hcov => flasque_vanishing U G hcov,
    hopf_s1_witness, ?_⟩
  intro I P U ord s D hcoc hreg
  refine ⟨fun i j x hi hj => ?_, hreg⟩
  have h := hcoc i j x hi hj
  omega
