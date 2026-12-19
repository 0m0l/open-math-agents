import OMAStatements.S_mo_333080

open OMA.S_mo_333080

private theorem cluster_inter {α : Type*} [TopologicalSpace α]
    {F : Filter α} {a : α} {s t : Set α} (h : ClusterPt a F)
    (hs : s ∈ nhds a) (ht : t ∈ F) : (s ∩ t).Nonempty := by
  let _ : Filter.NeBot (nhds a ⊓ F) := h
  exact Filter.nonempty_of_mem
    (Filter.inter_mem (Filter.mem_inf_of_left hs) (Filter.mem_inf_of_right ht))

theorem OMA.solution : type_of% @OMA.S_mo_333080.main := by
  intro X _ hXL G _ _ hG
  classical
  let Pos : Set (ℕ → Ordinal.{0}) → Prop :=
    fun S => ∀ s ∈ G, (s ∩ S).Nonempty
  let A : ℕ → Set (ℕ → Ordinal.{0}) → Set Ordinal.{0} :=
    fun n S =>
      {a | Pos (S ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic a)}
  let T : ℕ → Set (ℕ → Ordinal.{0}) := fun n =>
    Nat.rec Set.univ
      (fun k S =>
        S ∩ (fun f : ℕ → Ordinal.{0} => f k) ⁻¹' Set.Iic (sInf (A k S)))
      n
  let x : ℕ → Ordinal.{0} := fun n => sInf (A n (T n))
  have hne : ∀ S : Set (ℕ → Ordinal.{0}), Pos S →
      Filter.NeBot (G ⊓ Filter.principal S) := by
    intro S hS
    apply Filter.neBot_iff.mpr
    intro hbot
    have hempty : (∅ : Set (ℕ → Ordinal.{0})) ∈ G ⊓ Filter.principal S := by
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨f, hf, hfS⟩ := hS _ (Filter.mem_inf_principal.mp hempty)
    exact hf hfS
  have hmap : ∀ n : ℕ,
      Filter.map (fun f : ℕ → Ordinal.{0} => f n) G ≤ Filter.principal (X n) := by
    intro n
    refine Filter.le_principal_iff.mpr ?_
    change (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' X n ∈ G
    apply Filter.mem_of_superset (hG (Filter.mem_principal_self _))
    intro f hf
    exact hf n (Set.mem_univ n)
  have hcluster : ∀ (n : ℕ) (S : Set (ℕ → Ordinal.{0})), Pos S →
      ∃ y ∈ X n,
        ClusterPt y
          (Filter.map (fun f : ℕ → Ordinal.{0} => f n)
            (G ⊓ Filter.principal S)) := by
    intro n S hS
    let _ : Filter.NeBot (G ⊓ Filter.principal S) := hne S hS
    apply hXL n
    exact (Filter.map_mono inf_le_left).trans (hmap n)
  have hcandidate : ∀ (n : ℕ) (S : Set (ℕ → Ordinal.{0})) (y : Ordinal.{0}),
      ClusterPt y
        (Filter.map (fun f : ℕ → Ordinal.{0} => f n)
          (G ⊓ Filter.principal S)) →
      y ∈ A n S := by
    intro n S y hy
    change Pos (S ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic y)
    intro s hsG
    have hST : s ∩ S ∈ G ⊓ Filter.principal S :=
      Filter.inter_mem (Filter.mem_inf_of_left hsG)
        (Filter.mem_inf_of_right (Filter.mem_principal_self S))
    have himg :
        (fun f : ℕ → Ordinal.{0} => f n) '' (s ∩ S) ∈
          Filter.map (fun f : ℕ → Ordinal.{0} => f n)
            (G ⊓ Filter.principal S) :=
      Filter.image_mem_map hST
    have hopen : IsOpen (Set.Iic y) := by
      rw [show Set.Iic y = Set.Iio (Order.succ y) by
        ext z
        simp only [Set.mem_Iic, Set.mem_Iio, Order.lt_succ_iff]]
      exact isOpen_Iio
    have hnbhd : Set.Iic y ∈ nhds y :=
      hopen.mem_nhds (Set.mem_Iic.mpr le_rfl)
    rcases cluster_inter hy hnbhd himg with ⟨a, haI, f, hf, rfl⟩
    exact ⟨f, hf.1, hf.2, haI⟩
  have hTpos : ∀ n : ℕ, Pos (T n) := by
    intro n
    induction n with
    | zero =>
        intro s hs
        simpa [T] using (Filter.nonempty_of_mem hs)
    | succ n ih =>
        obtain ⟨y, _, hy⟩ := hcluster n (T n) ih
        have hyA : y ∈ A n (T n) := hcandidate n (T n) y hy
        change Pos
          (T n ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic (x n))
        exact csInf_mem ⟨y, hyA⟩
  have hxX : ∀ n : ℕ, x n ∈ X n := by
    intro n
    obtain ⟨y, hyX, hy⟩ := hcluster n (T (n + 1)) (hTpos (n + 1))
    have hyA0 : y ∈ A n (T (n + 1)) := hcandidate n (T (n + 1)) y hy
    have hyA : y ∈ A n (T n) := by
      change Pos
        (T (n + 1) ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic y) at hyA0
      change Pos (T n ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic y)
      intro s hsG
      obtain ⟨f, hfs, hfT, hfy⟩ := hyA0 s hsG
      exact ⟨f, hfs, hfT.1, hfy⟩
    have hmem : Set.Iic (x n) ∈
        Filter.map (fun f : ℕ → Ordinal.{0} => f n)
          (G ⊓ Filter.principal (T (n + 1))) := by
      change (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic (x n) ∈
        G ⊓ Filter.principal (T (n + 1))
      apply Filter.mem_of_superset
        (Filter.mem_inf_of_right (Filter.mem_principal_self (T (n + 1))))
      intro f hf
      exact hf.2
    have hyx : y ≤ x n := by
      by_contra hnot
      have hcompl : (Set.Iic (x n))ᶜ ∈ nhds y :=
        isClosed_Iic.isOpen_compl.mem_nhds hnot
      rcases cluster_inter hy hcompl hmem with ⟨a, haC, haI⟩
      exact haC haI
    have hxy : x n ≤ y := csInf_le (OrderBot.bddBelow _) hyA
    have hxy' : y = x n := le_antisymm hyx hxy
    exact hxy' ▸ hyX
  have hcoord : ∀ n : ℕ,
      Filter.Tendsto (fun f : ℕ → Ordinal.{0} => f n)
        (G ⊓ Filter.principal (T (n + 1))) (nhds (x n)) := by
    intro n
    rw [tendsto_order]
    constructor
    · intro b hb
      have hnot :
          ¬Pos (T n ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic b) := by
        intro hpos
        have hle : x n ≤ b :=
          csInf_le (OrderBot.bddBelow _) (show b ∈ A n (T n) from hpos)
        exact (not_le_of_gt hb) hle
      have hex : ∃ s, s ∈ G ∧
          ¬(s ∩
            (T n ∩ (fun f : ℕ → Ordinal.{0} => f n) ⁻¹' Set.Iic b)).Nonempty := by
        by_contra h
        apply hnot
        intro s hsG
        by_contra hsN
        apply h
        exact ⟨s, hsG, hsN⟩
      obtain ⟨s, hsG, hsEmpty⟩ := hex
      have hmem : {f : ℕ → Ordinal.{0} | b < f n} ∈
          G ⊓ Filter.principal (T (n + 1)) := by
        rw [Filter.mem_inf_principal]
        apply Filter.mem_of_superset hsG
        intro f hfs hfT
        by_contra hbf
        apply hsEmpty
        refine ⟨f, hfs, hfT.1, ?_⟩
        change f n ≤ b
        exact le_of_not_gt hbf
      exact hmem
    · intro c hc
      have hmem : {f : ℕ → Ordinal.{0} | f n < c} ∈
          G ⊓ Filter.principal (T (n + 1)) := by
        rw [Filter.mem_inf_principal]
        apply Filter.mem_of_superset
          (Filter.univ_mem : (Set.univ : Set (ℕ → Ordinal.{0})) ∈ G)
        intro f _ hfT
        exact lt_of_le_of_lt hfT.2 hc
      exact hmem
  let Hn : ℕ → Filter (ℕ → Ordinal.{0}) :=
    fun n => G ⊓ Filter.principal (T n)
  let H : Filter (ℕ → Ordinal.{0}) := ⨅ n, Hn n
  have hsucc : ∀ n : ℕ, Hn (n + 1) ≤ Hn n := by
    intro n
    change G ⊓ Filter.principal (T (n + 1)) ≤ G ⊓ Filter.principal (T n)
    exact inf_le_inf le_rfl
      (Filter.principal_mono.mpr (fun _ hf => hf.1))
  have hmono : ∀ m n : ℕ, m ≤ n → Hn n ≤ Hn m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hmn ih => exact (hsucc n).trans ih
  have hdir : Directed (· ≥ ·) Hn := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · exact hmono m (max m n) (Nat.le_max_left m n)
    · exact hmono n (max m n) (Nat.le_max_right m n)
  let _ : ∀ n, Filter.NeBot (Hn n) := fun n => hne (T n) (hTpos n)
  let _ : Filter.NeBot H := by
    dsimp [H]
    exact Filter.iInf_neBot_of_directed hdir (fun n => hne (T n) (hTpos n))
  have hHle : H ≤ nhds x := by
    rw [nhds_pi, Filter.le_pi]
    intro n
    exact (Filter.map_mono (iInf_le Hn (n + 1))).trans (hcoord n)
  have hHG : H ≤ G := by
    exact (iInf_le Hn 0).trans inf_le_left
  refine ⟨x, ?_, ?_⟩
  · intro n _
    exact hxX n
  · have hle : H ≤ nhds x ⊓ G := le_inf hHle hHG
    apply Filter.neBot_iff.mpr
    intro hbot
    have hemptyH : (∅ : Set (ℕ → Ordinal.{0})) ∈ H := by
      apply hle
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨f, hf⟩ := Filter.nonempty_of_mem hemptyH
    exact hf
