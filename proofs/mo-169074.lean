import OMAStatements.S_mo_169074

open OMA.S_mo_169074

theorem OMA.solution : type_of% @OMA.S_mo_169074.main := by
  intro Obj Hom cid ccomp IsExc hCat hMono
  rcases hCat with ⟨hid_l, hid_r, hassoc⟩
  have hcomp_tower :
      ∀ (F G : Obj) (PF PG : Nat → Obj)
        (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
        (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
        (s : Hom F G) (τ : ∀ n : Nat, Hom (PF n) (PG n)),
        IsGoodwillieTower ccomp IsExc F PF pF qF →
        IsGoodwillieTower ccomp IsExc G PG pG qG →
        (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
        IsTowerMor ccomp PF PG qF qG τ := by
    intro F G PF PG pF qF pG qG s τ hTF hTG hnat n
    have hExc : IsExc (n + 1) (PG n) := hMono n (PG n) (hTG.1 n)
    rcases hTF.2.1 (n + 1) (PG n) hExc (ccomp F G (PG n) (pG n) s) with ⟨h, _, hunique⟩
    have h1 : ccomp F (PF (n + 1)) (PG n)
        (ccomp (PF (n + 1)) (PG (n + 1)) (PG n) (qG n) (τ (n + 1))) (pF (n + 1)) =
        ccomp F G (PG n) (pG n) s := by
      rw [← hassoc, hnat (n + 1), hassoc, hTG.2.2 n]
    have h2 : ccomp F (PF (n + 1)) (PG n)
        (ccomp (PF (n + 1)) (PF n) (PG n) (τ n) (qF n)) (pF (n + 1)) =
        ccomp F G (PG n) (pG n) s := by
      rw [← hassoc, hTF.2.2 n, hnat n]
    exact (hunique _ h1).trans (hunique _ h2).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) Functoriality and uniqueness of the induced Goodwillie tower morphism
  · intro F G PF PG pF qF pG qG hTF hTG s
    have hex : ∀ n : Nat, ∃ h : Hom (PF n) (PG n),
        ccomp F (PF n) (PG n) h (pF n) = ccomp F G (PG n) (pG n) s ∧
        ∀ h' : Hom (PF n) (PG n),
          ccomp F (PF n) (PG n) h' (pF n) = ccomp F G (PG n) (pG n) s → h' = h :=
      fun n => hTF.2.1 n (PG n) (hTG.1 n) (ccomp F G (PG n) (pG n) s)
    let τ : ∀ n : Nat, Hom (PF n) (PG n) := fun n => Classical.choose (hex n)
    have hτ_nat : ∀ n : Nat,
        ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s :=
      fun n => (Classical.choose_spec (hex n)).1
    have hτ_uniq : ∀ τ' : ∀ n : Nat, Hom (PF n) (PG n),
        (∀ n : Nat, ccomp F (PF n) (PG n) (τ' n) (pF n) = ccomp F G (PG n) (pG n) s) →
        ∀ n : Nat, τ' n = τ n :=
      fun τ' hτ' n => (Classical.choose_spec (hex n)).2 (τ' n) (hτ' n)
    exact ⟨τ, hcomp_tower F G PF PG pF qF pG qG s τ hTF hTG hτ_nat, hτ_nat, hτ_uniq⟩
  -- (2) Exact bijection `Hom(F, G) ≃ Hom_Tower({P_n F}, {P_n G})` when `G` is convergent
  · intro F G PF PG pF qF pG qG hTF _ hConvG τ hτ
    let u : ∀ n : Nat, Hom F (PG n) := fun n => ccomp F (PF n) (PG n) (τ n) (pF n)
    have hu : ∀ n : Nat, ccomp F (PG (n + 1)) (PG n) (qG n) (u (n + 1)) = u n := by
      intro n
      dsimp only [u]
      rw [hassoc, hτ n, ← hassoc, hTF.2.2 n]
    rcases hConvG F u hu with ⟨s, hs, hs_uniq⟩
    refine ⟨s, fun n => (hs n).symm, ?_⟩
    intro s' hs'
    exact hs_uniq s' (fun n => (hs' n).symm)
  -- (3) Composition preservation of induced tower morphisms
  · intro F G H PF PG PH pF qF pG qG pH qH s t τ σ ρ hTF _ hTH hτ hσ hρ n
    rcases hTF.2.1 n (PH n) (hTH.1 n) (ccomp F H (PH n) (pH n) (ccomp F G H t s)) with
      ⟨h, _, hunique⟩
    have h1 : ccomp F (PF n) (PH n) (ρ n) (pF n) =
        ccomp F H (PH n) (pH n) (ccomp F G H t s) := hρ n
    have h2 : ccomp F (PF n) (PH n) (ccomp (PF n) (PG n) (PH n) (σ n) (τ n)) (pF n) =
        ccomp F H (PH n) (pH n) (ccomp F G H t s) := by
      rw [← hassoc, hτ n, hassoc, hσ n, ← hassoc]
    exact (hunique _ h1).trans (hunique _ h2).symm
  -- (4) Tower detection of isomorphisms for convergent functors
  · intro F G PF PG pF qF pG qG s τ hTF hTG hConvF hConvG hnat
    constructor
    · rintro ⟨t, hts, hst⟩ n
      rcases hTG.2.1 n (PF n) (hTF.1 n) (ccomp G F (PF n) (pF n) t) with ⟨r, hr, _⟩
      refine ⟨r, ?_, ?_⟩
      · rcases hTF.2.1 n (PF n) (hTF.1 n) (pF n) with ⟨h, _, hunique⟩
        have h1 : ccomp F (PF n) (PF n) (ccomp (PF n) (PG n) (PF n) r (τ n)) (pF n) = pF n := by
          rw [← hassoc, hnat n, hassoc, hr, ← hassoc, hts, hid_r]
        have h2 : ccomp F (PF n) (PF n) (cid (PF n)) (pF n) = pF n := hid_l F (PF n) (pF n)
        exact (hunique _ h1).trans (hunique _ h2).symm
      · rcases hTG.2.1 n (PG n) (hTG.1 n) (pG n) with ⟨h, _, hunique⟩
        have h1 : ccomp G (PG n) (PG n) (ccomp (PG n) (PF n) (PG n) (τ n) r) (pG n) = pG n := by
          rw [← hassoc, hr, hassoc, hnat n, ← hassoc, hst, hid_r]
        have h2 : ccomp G (PG n) (PG n) (cid (PG n)) (pG n) = pG n := hid_l G (PG n) (pG n)
        exact (hunique _ h1).trans (hunique _ h2).symm
    · intro hiso
      have hτ_mor : IsTowerMor ccomp PF PG qF qG τ :=
        hcomp_tower F G PF PG pF qF pG qG s τ hTF hTG hnat
      let r : ∀ n : Nat, Hom (PG n) (PF n) := fun n => Classical.choose (hiso n)
      have hr_l : ∀ n : Nat, ccomp (PF n) (PG n) (PF n) (r n) (τ n) = cid (PF n) :=
        fun n => (Classical.choose_spec (hiso n)).1
      have hr_r : ∀ n : Nat, ccomp (PG n) (PF n) (PG n) (τ n) (r n) = cid (PG n) :=
        fun n => (Classical.choose_spec (hiso n)).2
      have hr_mor : IsTowerMor ccomp PG PF qG qF r := by
        intro n
        have h1 : ccomp (PG (n + 1)) (PF (n + 1)) (PF n) (qF n) (r (n + 1)) =
            ccomp (PG (n + 1)) (PF n) (PF n)
              (ccomp (PF n) (PG n) (PF n) (r n) (τ n))
              (ccomp (PG (n + 1)) (PF (n + 1)) (PF n) (qF n) (r (n + 1))) := by
          rw [hr_l n, hid_l]
        rw [h1, ← hassoc, hassoc (PG (n + 1)) (PF (n + 1)) (PF n) (PG n) (τ n) (qF n) (r (n + 1)),
          ← hτ_mor n, ← hassoc (PG (n + 1)) (PF (n + 1)) (PG (n + 1)) (PG n) (qG n) (τ (n + 1)) (r (n + 1)),
          hr_r (n + 1), hid_r]
      let u : ∀ n : Nat, Hom G (PF n) := fun n => ccomp G (PG n) (PF n) (r n) (pG n)
      have hu : ∀ n : Nat, ccomp G (PF (n + 1)) (PF n) (qF n) (u (n + 1)) = u n := by
        intro n
        dsimp only [u]
        rw [hassoc, hr_mor n, ← hassoc, hTG.2.2 n]
      rcases hConvF G u hu with ⟨t, ht, _⟩
      refine ⟨t, ?_, ?_⟩
      · have hconeF : ∀ n : Nat, ccomp F (PF (n + 1)) (PF n) (qF n) (pF (n + 1)) = pF n :=
          hTF.2.2
        rcases hConvF F pF hconeF with ⟨idF, _, hidF_uniq⟩
        have h1 : ∀ n : Nat, ccomp F F (PF n) (pF n) (ccomp F G F t s) = pF n := by
          intro n
          rw [hassoc, ht n, ← hassoc, ← hnat n, hassoc, hr_l n, hid_l]
        have h2 : ∀ n : Nat, ccomp F F (PF n) (pF n) (cid F) = pF n :=
          fun n => hid_r F (PF n) (pF n)
        exact (hidF_uniq _ h1).trans (hidF_uniq _ h2).symm
      · have hconeG : ∀ n : Nat, ccomp G (PG (n + 1)) (PG n) (qG n) (pG (n + 1)) = pG n :=
          hTG.2.2
        rcases hConvG G pG hconeG with ⟨idG, _, hidG_uniq⟩
        have h1 : ∀ n : Nat, ccomp G G (PG n) (pG n) (ccomp G F G s t) = pG n := by
          intro n
          rw [hassoc, ← hnat n, ← hassoc, ht n, hassoc, hr_r n, hid_l]
        have h2 : ∀ n : Nat, ccomp G G (PG n) (pG n) (cid G) = pG n :=
          fun n => hid_r G (PG n) (pG n)
        exact (hidG_uniq _ h1).trans (hidG_uniq _ h2).symm
  -- (5) Induced morphisms on homogeneous layers `D_{n+1} = fib(q_n)`
  · intro z hz_r PF PG DF DG qF qG iF iG τ hFibF hFibG hτ n
    have hcomp0 : ccomp (DF n) (PG (n + 1)) (PG n) (qG n)
        (ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n)) = z (DF n) (PG n) := by
      rw [hassoc, hτ n, ← hassoc, (hFibF n).1, hz_r]
    exact (hFibG n).2 (DF n) (ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n)) hcomp0
