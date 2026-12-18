import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1

/-! The hexagon arc lists adapt forwardArc from the Apache-2.0 reduction
Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.R2.

The cubic_three_nbrs lemma is from the Apache-2.0 parent reduction.

Assemble a graph cycle from disjoint paths through a cyclic sequence of hexagons. -/

open SimpleGraph
open scoped Classical

private lemma ringOfPieces {V : Type} {G : SimpleGraph V} {m : ℕ}
    (p : Fin (m+1) → List V) (a b : Fin (m+1) → V)
    (start : ∀ i, (p i).head? = some (a i)) (finish : ∀ i, (p i).getLast? = some (b i))
    (chain : ∀ i, (p i).IsChain G.Adj) (nd : ∀ i, (p i).Nodup)
    (apart : ∀ i j, i ≠ j → (p i).Disjoint (p j))
    (next : ∀ i, G.Adj (b i) (a (i+1)))
    (size : 3 ≤ ∑ i, (p i).length) : cycleGraph (∑ i, (p i).length) ⊑ G := by
  let L := (List.ofFn p).flatten
  have len : L.length = ∑ i, (p i).length := by
    simp only [L, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [← len]
  apply OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G L (len ▸ size)
  · apply List.nodup_flatten.mpr
    constructor
    · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact nd
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa only [List.getElem_ofFn] using apart ⟨i, by simpa using hi⟩
        ⟨j, by simpa using hj⟩ (by intro he; exact (Nat.ne_of_lt hij) (congrArg Fin.val he))
  · have nonempty (i) : p i ≠ [] := by
      intro he
      simpa [he] using start i
    apply (List.isChain_flatten (by intro h; obtain ⟨i, hi⟩ := List.mem_ofFn.mp h; exact nonempty i hi)).mpr
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact chain i
    · apply List.isChain_ofFn.mpr
      intro i hi x hx y hy
      simp only [finish, start, Option.mem_some_iff] at hx hy
      subst x
      subst y
      let t : Fin (m+1) := ⟨i, by omega⟩
      have e : t + 1 = ⟨i+1, hi⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt]
        show i < m
        omega
      exact e ▸ next t
  · intro h
    have n₁ : p 0 ≠ [] := by intro e; simpa [e] using start 0
    have n₂ : p (Fin.last m) ≠ [] := by intro e; simpa [e] using finish (Fin.last m)
    have first : L.head h = a 0 := by
      have he : L.head? = some (a 0) := by
        dsimp only [L]
        rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ n₁, start]
      simpa [List.head?_eq_some_head h] using he
    have last : L.getLast h = b (Fin.last m) := by
      have he : L.getLast? = some (b (Fin.last m)) := by
        dsimp only [L]
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
        simpa [List.getLast?_append_of_ne_nil _ n₂] using finish (Fin.last m)
      simpa [List.getLast?_eq_some_getLast h] using he
    rw [first, last]
    simpa using next (Fin.last m)

private lemma cubic_three_nbrs {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : V, G.Adj v x → x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg v, hcard])
  intro x hx
  have hxm : x ∈ ({a, b, c} : Finset V) := by rw [heq, G.mem_neighborFinset]; exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm


/- Six-cycle rotation. Sources for the cubic-neighborhood count and graph automorphism
subgroup: open-math-agents, Erdos64.erdos_64.R4 and Erdos64.erdos_64.R4.H2.R1.H2.R1.H2.R1,
Apache-2.0. -/

open SimpleGraph

private lemma rt_adj : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
private lemma rt_prev : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 5) := by decide

private lemma rt_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ x, G.degree x = 3) (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (apart : ∀ i j, c i ≠ w j) (sp : ∀ i, G.Adj (c i) (w i)) (i : Fin 6)
    {x : V} (hx : G.Adj (c i) x) : x = c (i+1) ∨ x = c (i+5) ∨ x = w i := by
  classical
  let S : Finset V := {c (i+1), c (i+5), w i}
  have dis : ∀ i : Fin 6, i+1 ≠ i+5 := by decide
  have hs : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨c.injective.ne (dis i), apart _ _⟩),
      Finset.card_insert_of_notMem (by simp [apart]), Finset.card_singleton]
  have hsub : S ⊆ G.neighborFinset (c i) := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    · exact c.toHom.map_rel' (rt_adj i)
    · exact c.toHom.map_rel' (rt_prev i)
    · exact sp i
  have eq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hd, hs])
  have hm : x ∈ S := eq.symm ▸ ((G.mem_neighborFinset _ _).mpr hx)
  simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hm

private lemma rt_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (c : (cycleGraph 6).Copy G) {i j : Fin 6} (h : g (c i) = c j) :
    Set.range (g ∘ c) = Set.range c := uniq (g.toCopy.comp c) c ⟨i,j,h⟩

private lemma rt_affine (f : Fin 6 → Fin 6) (inj : Function.Injective f)
    (adj : ∀ i : Fin 6, (cycleGraph 6).Adj (f i) (f (i+1))) :
    (∀ i, f i = f 0 + i) ∨ (∀ i, f i = f 0 - i) := by
  have nxt : ∀ a b d e : Fin 6, (cycleGraph 6).Adj a b → (cycleGraph 6).Adj b d →
      (cycleGraph 6).Adj b e → a ≠ d → a ≠ e → d = e := by decide
  have align (h : Fin 6 → Fin 6) (had : ∀ i, (cycleGraph 6).Adj (h i) (h (i+1)))
      (hi : Function.Injective h) (hz : f 0 = h 0) (ho : f 1 = h 1) : ∀ i, f i = h i := by
    have step (i : Fin 6) (a : f i = h i) (b : f (i+1) = h (i+1)) :
        f ((i+1)+1) = h ((i+1)+1) := by
      have ne : ∀ i : Fin 6, i ≠ (i+1)+1 := by decide
      exact nxt (f i) (f (i+1)) _ _ (adj i) (adj (i+1)) (b ▸ had (i+1))
        (inj.ne (ne i)) (a ▸ hi.ne (ne i))
    have h2 := step 0 hz ho
    have h3 := step 1 ho h2
    have h4 := step 2 h2 h3
    have h5 := step 3 h3 h4
    intro i
    fin_cases i <;> assumption
  have cases1 : ∀ a b : Fin 6, (cycleGraph 6).Adj a b → b = a+1 ∨ b = a-1 := by decide
  rcases cases1 _ _ (adj 0) with h | h
  · left
    exact align (fun i ↦ f 0 + i) (by intro i; simpa [add_assoc] using rt_adj (f 0 + i))
      (add_right_injective _) (by simp) h
  · right
    have a : ∀ x i : Fin 6, (cycleGraph 6).Adj (x-i) (x-(i+1)) := by decide
    exact align (fun i ↦ f 0 - i) (a _) (fun x y eq ↦ by simpa using eq) (by simp) h

private def RtCollar {V : Type} (G : SimpleGraph V) :=
  ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧ ∀ i, G.Adj (c i) (w i)

private lemma rt_three {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (c : (cycleGraph 6).Copy G) (g : G ≃g G) (h3 : ∀ v, g (g (g v)) = v)
    (same : Set.range (g ∘ c) = Set.range c) :
    (∀ i, g (c i) = c i) ∨ (∀ i, g (c i) = c (i+2)) ∨ (∀ i, g (c i) = c (i+4)) := by
  classical
  have ex (i : Fin 6) : ∃ j, c j = g (c i) := by
    change g (c i) ∈ Set.range c
    rw [← same]
    exact ⟨i,rfl⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j eq
    exact c.injective (g.injective ((hf i).symm.trans ((congrArg c eq).trans (hf j))))
  obtain ⟨w, apart, sp⟩ := col c
  have adj (i : Fin 6) : (cycleGraph 6).Adj (f i) (f (i+1)) := by
    have ha : G.Adj (c (f i)) (c (f (i+1))) := by
      rw [hf, hf]
      exact g.map_rel_iff.mpr (c.toHom.map_rel' (rt_adj i))
    rcases rt_neighbors hd c w apart sp (f i) ha with h | h | h
    · rw [c.injective h]
      exact rt_adj _
    · rw [c.injective h]
      exact rt_prev _
    · exact False.elim (apart _ _ h)
  have cub (i : Fin 6) : f (f (f i)) = i := c.injective (show c (f (f (f i))) = c i by rw [hf, hf, hf, h3])
  rcases rt_affine f inj adj with h | h
  · have hz := cub 0
    rw [h (f (f 0)), h (f 0)] at hz
    have poss : ∀ a : Fin 6, a+(a+a)=0 → a=0 ∨ a=2 ∨ a=4 := by decide
    rcases poss _ hz with eq | eq | eq
    · exact Or.inl (fun i ↦ by rw [← hf, h, eq, zero_add])
    · exact Or.inr (Or.inl (fun i ↦ by rw [← hf, h, eq, add_comm]))
    · exact Or.inr (Or.inr (fun i ↦ by rw [← hf, h, eq, add_comm]))
  · left
    intro i
    have h0 := cub i
    rw [h (f (f i)), h (f i)] at h0
    have e : f i = i := by simpa using h0
    rw [← hf, e]

private lemma rt_propagate {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Connected) (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (cover : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (g : G ≃g G) (h3 : ∀ v, g (g (g v)) = v) (x : V) (fix : g x = x) :
    ∀ y, g y = y := by
  have step {a b : V} (ha : g a = a) (hab : G.Adj a b) : g b = b := by
    obtain ⟨c, rfl⟩ := cover a
    have hc : ∀ i, g (c i) = c i := by
      rcases rt_three hd col c g h3 (rt_map g uniq c ha) with h | h | h
      · exact h
      · exact False.elim ((by decide : (0:Fin 6)+2 ≠ 0) (c.injective ((h 0).symm.trans ha)))
      · exact False.elim ((by decide : (0:Fin 6)+4 ≠ 0) (c.injective ((h 0).symm.trans ha)))
    obtain ⟨w, apart, sp⟩ := col c
    rcases rt_neighbors hd c w apart sp 0 hab with rfl | rfl | rfl
    · exact hc _
    · exact hc _
    · have hwb := g.map_rel_iff.mpr (sp 0)
      rw [ha] at hwb
      rcases rt_neighbors hd c w apart sp 0 hwb with h | h | h
      · exact False.elim (apart _ _ (g.injective ((hc _).trans h.symm)))
      · exact False.elim (apart _ _ (g.injective ((hc _).trans h.symm)))
      · exact h
  intro y
  have path := (G.reachable_iff_reflTransGen x y).mp (conn.preconnected x y)
  induction path with
  | refl => exact fix
  | tail _ last ih => exact step ih last

private theorem rt_rotate {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (conn : G.Connected) (hd : ∀ v, G.degree v = 3) (col : RtCollar G)
    (cover : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (uniq : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y) (c : (cycleGraph 6).Copy G) :
    ∃ g : G ≃g G, (∀ v, g (g (g v)) = v) ∧ ∀ i : Fin 6, g (c i) = c (i+2) := by
  classical
  let R := Set.range c
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {g | (∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) ∧
          (∀ x, g x ∈ R ↔ x ∈ R)}
      mul_mem' := fun hg hh ↦ ⟨fun x y ↦ (hg.1 _ _).trans (hh.1 x y),
        fun x ↦ (hg.2 _).trans (hh.2 x)⟩
      one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      inv_mem' := fun {g} hg ↦ ⟨fun x y ↦ by simpa using (hg.1 (g.symm x) (g.symm y)).symm,
        fun x ↦ by simpa using (hg.2 (g.symm x)).symm⟩ }
  have orb : MulAction.orbit A (c 0) = R := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (a.property.2 _).mpr (Set.mem_range_self 0)
    · rintro ⟨i,rfl⟩
      obtain ⟨g, hg⟩ := vt (c 0) (c i)
      have same := rt_map g uniq c hg
      have keeps (x : V) : g x ∈ R ↔ x ∈ R := by
        change g x ∈ Set.range c ↔ x ∈ Set.range c
        conv_lhs => rw [← same]
        constructor
        · rintro ⟨j,h⟩
          exact ⟨j,g.injective h⟩
        · rintro ⟨j,rfl⟩
          exact ⟨j,rfl⟩
      exact ⟨⟨g.toEquiv, ⟨fun _ _ ↦ g.map_rel_iff, keeps⟩⟩, hg⟩
  have dv := (MulAction.stabilizer A (c 0)).index_dvd_card
  rw [MulAction.index_stabilizer, orb, show R.ncard = 6 by
    exact (Set.ncard_range_of_injective (f := (c : Fin 6 → V)) c.injective).trans (Nat.card_fin 6)] at dv
  have d3 : 3 ∣ Nat.card A := (by decide : 3 ∣ 6).trans dv
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G:=A) 3 d3
  let g : G ≃g G := ⟨a.val, a.property.1 _ _⟩
  have gp : ∀ v, g (g (g v)) = v := by
    intro v
    have one : a^3 = 1 := ha ▸ pow_orderOf_eq_one a
    exact congrArg (fun b : A ↦ b.val v) one
  have same : Set.range (g ∘ c) = Set.range c := by
    have mem : g (c 0) ∈ R := (a.property.2 _).mpr (Set.mem_range_self 0)
    obtain ⟨j, hj⟩ := mem
    exact rt_map g uniq c hj.symm
  rcases rt_three hd col c g gp same with fixed | pos | neg
  · have afix := rt_propagate conn hd col cover uniq g gp (c 0) (fixed 0)
    have eq : a = 1 := Subtype.ext (Equiv.ext afix)
    rw [eq, orderOf_one] at ha
    contradiction
  · exact ⟨g, gp, pos⟩
  · refine ⟨g.trans g, fun x ↦ ?_, fun i ↦ ?_⟩
    · exact (gp (g (g (g x)))).trans (gp x)
    · change g (g (c i)) = c (i+2)
      rw [neg, neg]
      exact congrArg c ((by decide : ∀ i : Fin 6, i+4+4 = i+2) i)

private structure PortGraph (B : Type) where
  dest : B → Fin 6 → B
  port : B → Fin 6 → Fin 6
  newBlock : ∀ x i, dest x i ≠ x
  separate : ∀ x, Function.Injective (dest x)
  returnBlock : ∀ x i, dest (dest x i) (port x i) = x
  returnPort : ∀ x i, port (dest x i) (port x i) = i

private def aperture (i j : Fin 6) : ℕ := min (i - j).val (j - i).val

private def stepWidth (n : ℕ) : ℕ := if n % 3 = 0 then 2 else 1


private def anglePower (p q r : ℕ) : Prop :=
  ∃ k a b : ℕ, 2 ≤ k ∧ a ≤ p ∧ b ≤ q ∧ 2*p + 3*q + 4*r + 4*a + 2*b = 2^k

private theorem anglePower_of_window {p q r k : ℕ} (hk : 2 ≤ k)
    (hq : 1 ≤ q) (hpar : q % 2 = 0)
    (hl : 2*p + 3*q + 4*r ≤ 2^k) (hu : 2^k ≤ 6*p + 5*q + 4*r) :
    anglePower p q r := by
  have hmod : 2^k % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  let x := (2^k - (2*p + 3*q + 4*r)) / 2
  have hx : 2*x + (2*p + 3*q + 4*r) = 2^k := by dsimp [x]; omega
  by_cases h : x / 2 ≤ p
  · exact ⟨k, x/2, x%2, hk, h, by omega, by omega⟩
  · exact ⟨k, p, x - 2*p, hk, le_rfl, by omega, by omega⟩

private theorem anglePower_of_wide_window {p q r : ℕ} (hq : 1 ≤ q) (he : q % 2 = 0)
    (hs : 3 ≤ p+q+r) (hw : q + 4*r ≤ 2*p) : anglePower p q r := by
  let n := 2*p + 3*q + 4*r
  have hn : 4 ≤ n := by dsimp [n]; omega
  let k := Nat.log 2 n + 1
  have lower := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have upper := Nat.pow_log_le_self 2 (x := n) (by omega)
  have hk : 2 ≤ k := by
    have hh : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp; omega)
    dsimp [k]
    omega
  apply anglePower_of_window hk hq he
  · exact lower.le
  · dsimp [k]
    rw [pow_succ]
    dsimp [n] at upper ⊢
    omega

private theorem anglePower_of_periodic_path
    {ones twos e₁ e₂ e₃ : ℕ}
    (h₁ : ones ≤ 2*twos+2) (h₂ : 2*twos ≤ ones+2)
    (he : e₁+e₂+e₃=1 ∨ (e₁+e₂+e₃=3 ∧ 1 ≤ e₂))
    (hn : 3 ≤ ones+e₁+(twos+e₂)+e₃) (hp : (twos+e₂)%2=0) :
    anglePower (ones+e₁) (twos+e₂) e₃ ∨
    (ones=2 ∧ twos=0 ∧ e₁=1 ∧ e₂=0 ∧ e₃=0) ∨
    (ones=0 ∧ twos=0 ∧ e₁=0 ∧ e₂=2 ∧ e₃=1) ∨
    (ones=2 ∧ twos=1 ∧ e₁=0 ∧ e₂=1 ∧ e₃=2) := by
  by_cases hq : twos+e₂=0
  · by_cases hr : e₃=0
    · right; left; omega
    · left
      refine ⟨3,0,0,by decide,by omega,by omega,?_⟩
      norm_num
      omega
  by_cases hw : twos+e₂ + 4*e₃ ≤ 2*(ones+e₁)
  · exact Or.inl (anglePower_of_wide_window (by omega) hp hn hw)
  let lo := 2*(ones+e₁)+3*(twos+e₂)+4*e₃
  let hi := 6*(ones+e₁)+5*(twos+e₂)+4*e₃
  by_cases h : lo ≤ 16 ∧ 16 ≤ hi
  · exact Or.inl (anglePower_of_window (k:=4) (by decide) (by omega) hp h.1 h.2)
  by_cases h' : lo ≤ 32 ∧ 32 ≤ hi
  · exact Or.inl (anglePower_of_window (k:=5) (by decide) (by omega) hp h'.1 h'.2)
  dsimp [lo, hi] at h h'
  right; right
  omega
private def turnClass {I : Type} [Fintype I] (u v : I → Fin 6) (d : ℕ) : Finset I :=
  Finset.univ.filter (fun t ↦ aperture (u t) (v t) = d)

private def turnRev (i j : Fin 6) (long : Bool) : Bool :=
  if long then decide ((j-i).val ≤ (i-j).val) else decide ((i-j).val ≤ (j-i).val)

private theorem turnCost : ∀ (i j : Fin 6) (a b : Bool), i ≠ j →
    (a = true → aperture i j = 1) → (b = true → aperture i j = 2) →
    (if turnRev i j (a || b) then (i-j).val else (j-i).val) + 1 =
      (if aperture i j = 1 then 2 else 0) + (if aperture i j = 2 then 3 else 0) +
      (if aperture i j = 3 then 4 else 0) + (if a then 4 else 0) + (if b then 2 else 0) := by
  decide

private theorem chooseTurns {I : Type} [Fintype I] (u v : I → Fin 6) (hne : ∀ i, u i ≠ v i)
    {a b : ℕ} (ha : a ≤ (turnClass u v 1).card) (hb : b ≤ (turnClass u v 2).card) :
    ∃ which : I → Bool,
      (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) =
      2*(turnClass u v 1).card + 3*(turnClass u v 2).card + 4*(turnClass u v 3).card +
        4*a + 2*b := by
  classical
  obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨B, hB, hcardB⟩ := Finset.exists_subset_card_eq hb
  refine ⟨fun i ↦ turnRev (u i) (v i) (decide (i ∈ A) || decide (i ∈ B)), ?_⟩
  have eq (i : I) := turnCost (u i) (v i) (decide (i ∈ A)) (decide (i ∈ B)) (hne i)
    (fun h ↦ (Finset.mem_filter.mp (hA (of_decide_eq_true h))).2)
    (fun h ↦ (Finset.mem_filter.mp (hB (of_decide_eq_true h))).2)
  simp only [eq, Finset.sum_add_distrib, decide_eq_true_eq]
  have count (p : I → Prop) [DecidablePred p] (k : ℕ) :
      (∑ i, if p i then k else 0) = k * (Finset.univ.filter p).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  simp only [count, turnClass, Finset.filter_mem_eq_inter, Finset.univ_inter, hcardA, hcardB]

private theorem countTwosInRun (s n : ℕ) :
    (∑ i : Fin n, if stepWidth (s+i.val) = 2 then 1 else 0) =
      (s+n+2)/3 - (s+2)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : (s+n)%3=0 <;> simp [stepWidth,h] <;> omega

private theorem countOnesInRun (s n : ℕ) :
    (∑ i : Fin n, if stepWidth (s+i.val) = 1 then 1 else 0) =
      n - ((s+n+2)/3 - (s+2)/3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : (s+n)%3=0 <;> simp [stepWidth,h] <;> omega

private theorem countsInRun (s n : ℕ) :
    let p := (Finset.univ.filter (fun i : Fin n ↦ stepWidth (s+i.val) = 1)).card
    let q := (Finset.univ.filter (fun i : Fin n ↦ stepWidth (s+i.val) = 2)).card
    p+q=n ∧ p ≤ 2*q+2 ∧ 2*q ≤ p+2 := by
  classical
  simp only
  have h1 := countOnesInRun s n
  have h2 := countTwosInRun s n
  rw [Finset.sum_boole] at h1 h2
  simp only [Nat.cast_id] at h1 h2
  rw [h1,h2]
  omega

private structure PortTrail {B : Type} (P : PortGraph B) (m : ℕ) where
  point : ℕ → B
  leave : ℕ → Fin 6
  distinct : ∀ {i j}, i ≤ m → j ≤ m → point i = point j → i = j
  edge : ∀ i, i < m → P.dest (point i) (leave i) = point (i+1)
  pattern : ∀ i, i+1 < m →
    aperture (P.port (point i) (leave i)) (leave (i+1)) = stepWidth (i+1)

private lemma longestTrail {B : Type} [Fintype B] [Nonempty B] (P : PortGraph B) :
    ∃ (m : ℕ) (t : PortTrail P m), 1 ≤ m ∧
      ∀ j, aperture (P.port (t.point (m-1)) (t.leave (m-1))) j = stepWidth m →
        ∃ i, i + 1 < m ∧ t.point i = P.dest (t.point m) j := by
  classical
  let size := Fintype.card B
  let x : B := Classical.choice ‹Nonempty B›
  let y := P.dest x 0
  have hy : y ≠ x := P.newBlock x 0
  have t1 : PortTrail P 1 := {
    point := fun i ↦ if i=0 then x else y
    leave := fun _ ↦ 0
    distinct := by intro i j hi hj he; interval_cases i <;> interval_cases j <;> simp_all
    edge := by
      intro i hi
      have he : i=0 := by omega
      subst i
      rfl
    pattern := by intro i hi; omega }
  have bound {m : ℕ} (p : PortTrail P m) : m+1 ≤ size := by
    have h := Fintype.card_le_of_injective (fun i : Fin (m+1) ↦ p.point i.val)
      (fun a b h ↦ Fin.ext (p.distinct (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h))
    simpa [size] using h
  have terms : ∃ n : ℕ, ∃ m, 1 ≤ m ∧ Nonempty (PortTrail P m) ∧ m+n=size :=
    ⟨size-1, 1, le_rfl, ⟨t1⟩, by have := bound t1; omega⟩
  obtain ⟨m, hm, ⟨t⟩, ht⟩ := Nat.find_spec terms
  refine ⟨m, t, hm, ?_⟩
  intro j hj
  let z := P.dest (t.point m) j
  have found : ∃ i, i ≤ m ∧ t.point i = z := by
    by_contra no
    push Not at no
    let p' (i : ℕ) := if i ≤ m then t.point i else z
    let e' (i : ℕ) := if i < m then t.leave i else j
    let t' : PortTrail P (m+1) := {
      point := p'
      leave := e'
      distinct := by
        intro i k hi hk eq
        dsimp only [p'] at eq
        split at eq <;> split at eq
        · exact t.distinct (by assumption) (by assumption) eq
        · exact (no _ (by assumption) eq).elim
        · exact (no _ (by assumption) eq.symm).elim
        · omega
      edge := by
        intro i hi
        by_cases h : i < m
        · simpa [p',e',h,show i ≤ m by omega,show i+1 ≤ m by omega] using t.edge i h
        · have : i=m := by omega
          subst i
          simp [p',e',z]
      pattern := by
        intro i hi
        have h : i < m := by omega
        by_cases hl : i+1 < m
        · simpa [p',e',h,hl,show i ≤ m by omega] using t.pattern i hl
        · have hu : i+1=m := by omega
          have hv : m-1=i := by omega
          simpa [p',e',h,hu,hv,show i ≤ m by omega] using hj }
    have hb := bound t'
    have hh := Nat.find_min' terms
      (show ∃ n, 1 ≤ n ∧ Nonempty (PortTrail P n) ∧ n + (size-(m+1)) = size from
        ⟨m+1, by omega, ⟨t'⟩, by omega⟩)
    omega
  obtain ⟨i, hi, e⟩ := found
  have im : i ≠ m := by rintro rfl; exact P.newBlock _ _ e.symm
  have ip : i+1 ≠ m := by
    intro eq
    have back := P.returnBlock (t.point i) (t.leave i)
    rw [t.edge i (by omega), eq] at back
    have same := P.separate (t.point m) (back.trans e)
    have hnot : ∀ k : Fin 6, aperture k k = 0 := by decide
    have sub : m-1=i := by omega
    rw [sub, same, hnot] at hj
    unfold stepWidth at hj
    split at hj <;> omega
  exact ⟨i, by omega, e⟩

private def arcList (i j : Fin 6) (rev : Bool) : List (Fin 6) :=
  if rev then ((List.range ((i-j).val+1)).map (fun k : ℕ ↦ j + Fin.ofNat 6 k)).reverse
  else (List.range ((j-i).val+1)).map (fun k : ℕ ↦ i + Fin.ofNat 6 k)

private lemma arcSpec : ∀ (i j : Fin 6) (rev : Bool),
    (arcList i j rev).head? = some i ∧ (arcList i j rev).getLast? = some j ∧
    (arcList i j rev).IsChain (cycleGraph 6).Adj ∧ (arcList i j rev).Nodup ∧
    (arcList i j rev).length = (if rev then (i-j).val else (j-i).val) + 1 := by
  decide

private lemma portLiftDisjoint {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {m : ℕ} (x : Fin (m+1) → B) 
    (u v : Fin (m+1) → Fin 6) (which : Fin (m+1) → Bool)
    (fresh : ∀ {i j}, i ≠ j → x i = x j →
      (arcList (u i) (v i) (which i)).Disjoint (arcList (u j) (v j) (which j)))
    (link : ∀ i, P.dest (x i) (v i) = x (i+1))
    (back : ∀ i, P.port (x i) (v i) = u (i+1))
    (n : ℕ) (hn : 3 ≤ n)
    (hlen : (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n) :
    cycleGraph n ⊑ G := by
  let idx (i) := arcList (u i) (v i) (which i)
  let p (i) := (idx i).map (c (x i))
  have cert i := arcSpec (u i) (v i) (which i)
  have pn : ∑ i, (p i).length = n := by
    simp only [p, idx, List.length_map, fun i ↦ (cert i).2.2.2.2]
    exact hlen
  rw [← pn]
  apply ringOfPieces p (fun i ↦ c (x i) (u i)) (fun i ↦ c (x i) (v i))
  · intro i
    simp only [p, idx, List.head?_map, (cert i).1, Option.map_some]
  · intro i
    simp only [p, idx, List.getLast?_map, (cert i).2.1, Option.map_some]
  · intro i
    exact List.isChain_map_of_isChain _ (fun _ _ h ↦ (c (x i)).toHom.map_adj h) (cert i).2.2.1
  · intro i
    exact (cert i).2.2.2.1.map (c (x i)).injective
  · intro i j ne
    apply List.disjoint_left.mpr
    intro z hi hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hj
    by_cases eqx : x i = x j
    · rw [← eqx] at he
      have eqts := (c _).injective he
      subst t
      exact List.disjoint_left.mp (fresh ne eqx) hs ht
    · exact disj eqx s t he.symm
  · intro i
    simpa only [link, back] using spoke (x i) (v i)
  · omega


private lemma portLift {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {m : ℕ} (x : Fin (m+1) → B) (xin : Function.Injective x)
    (u v : Fin (m+1) → Fin 6) (which : Fin (m+1) → Bool)
    (link : ∀ i, P.dest (x i) (v i) = x (i+1))
    (back : ∀ i, P.port (x i) (v i) = u (i+1))
    (n : ℕ) (hn : 3 ≤ n)
    (hlen : (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n) :
    cycleGraph n ⊑ G := by
  let idx (i) := arcList (u i) (v i) (which i)
  let p (i) := (idx i).map (c (x i))
  have cert i := arcSpec (u i) (v i) (which i)
  have pn : ∑ i, (p i).length = n := by
    simp only [p, idx, List.length_map, fun i ↦ (cert i).2.2.2.2]
    exact hlen
  rw [← pn]
  apply ringOfPieces p (fun i ↦ c (x i) (u i)) (fun i ↦ c (x i) (v i))
  · intro i
    simp only [p, idx, List.head?_map, (cert i).1, Option.map_some]
  · intro i
    simp only [p, idx, List.getLast?_map, (cert i).2.1, Option.map_some]
  · intro i
    exact List.isChain_map_of_isChain _ (fun _ _ h ↦ (c (x i)).toHom.map_adj h) (cert i).2.2.1
  · intro i
    exact (cert i).2.2.2.1.map (c (x i)).injective
  · intro i j ne
    apply List.disjoint_left.mpr
    intro z hi hj
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, _, he⟩ := List.mem_map.mp hj
    exact disj (fun e ↦ ne (xin e)) s t he.symm
  · intro i
    simpa only [link, back] using spoke (x i) (v i)
  · omega

private lemma terminalPair (i : Fin 6) (m : ℕ) : ∃ a b : Fin 6,
    aperture i a = stepWidth m ∧ aperture i b = stepWidth m ∧ aperture a b = 2 ∧ a ≠ b := by
  have tab : ∀ (i : Fin 6) (d : Fin 3), d.val = 1 ∨ d.val = 2 →
      ∃ a b : Fin 6, aperture i a = d.val ∧ aperture i b = d.val ∧ aperture a b = 2 ∧ a ≠ b := by
    decide
  unfold stepWidth
  split
  · exact tab i 2 (Or.inr rfl)
  · exact tab i 1 (Or.inl rfl)

private structure BackEdges {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m) where
  a : Fin 6
  b : Fin 6
  i : ℕ
  j : ℕ
  lt : i < j
  inner : j+1 < m
  closeA : t.point i = P.dest (t.point m) a
  closeB : t.point j = P.dest (t.point m) b
  widthA : aperture (P.port (t.point (m-1)) (t.leave (m-1))) a = stepWidth m
  widthB : aperture (P.port (t.point (m-1)) (t.leave (m-1))) b = stepWidth m
  tip : aperture a b = 2

private lemma takeBackEdges {B : Type} [Fintype B] [Nonempty B] (P : PortGraph B) :
    ∃ (m : ℕ) (t : PortTrail P m), Nonempty (BackEdges t) := by
  obtain ⟨m, t, _, terminal⟩ := longestTrail P
  obtain ⟨a,b,ha,hb,hab,hne⟩ := terminalPair (P.port (t.point (m-1)) (t.leave (m-1))) m
  obtain ⟨i,hi,ea⟩ := terminal a ha
  obtain ⟨j,hj,eb⟩ := terminal b hb
  have ij : i ≠ j := by
    rintro rfl
    exact hne (P.separate _ (ea.symm.trans eb))
  rcases lt_or_gt_of_ne ij with l | l
  · exact ⟨m,t,⟨⟨a,b,i,j,l,hj,ea,eb,ha,hb,hab⟩⟩⟩
  · have hab' : aperture b a = 2 := by simpa [aperture,min_comm] using hab
    exact ⟨m,t,⟨⟨b,a,j,i,l,hi,eb,ea,hb,ha,hab'⟩⟩⟩

private structure PortRing {B : Type} (P : PortGraph B) (n : ℕ) [NeZero n] where
  pos : Fin n → B
  u : Fin n → Fin 6
  v : Fin n → Fin 6
  injective : Function.Injective pos
  ahead : ∀ i, P.dest (pos i) (v i) = pos (i+1)
  back : ∀ i, P.port (pos i) (v i) = u (i+1)

private lemma PortRing.different {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n]
    (R : PortRing P n) (hn : 3 ≤ n) (i : Fin n) : R.u i ≠ R.v i := by
  let j := i-1
  have hj : j+1=i := sub_add_cancel _ _
  have ha := P.returnBlock (R.pos j) (R.v j)
  rw [R.ahead, R.back, hj] at ha
  intro he
  rw [he, R.ahead] at ha
  have eq := R.injective ha
  have eq' : i+1+1=i := by rw [eq,hj]
  have one : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have eq2 : (1 : Fin n) + 1 = 0 := by
    apply add_left_cancel (a:=i)
    simpa [add_assoc] using eq'
  have hv := congrArg Fin.val eq2
  simp only [Fin.val_add, one, Fin.val_zero, Nat.mod_eq_of_lt (show 1+1 < n by omega)] at hv
  omega

private lemma powerOfRing {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    {n : ℕ} [NeZero n] (R : PortRing P n) (hn : 3 ≤ n)
    (pow : anglePower (turnClass R.u R.v 1).card (turnClass R.u R.v 2).card
      (turnClass R.u R.v 3).card) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,a,b,hk,ha,hb,he⟩ := pow
    obtain ⟨ch, hch⟩ := chooseTurns _ _ (R.different hn) ha hb
    refine ⟨k,hk,portLift P c disj spoke R.pos R.injective R.u R.v ch R.ahead R.back _
      (le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)) (hch.trans he)⟩

private def intervalRing {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (s l : ℕ) (a b : Fin 6) (hsm : s+l+1 < m)
    (ha : P.dest (t.point m) a = t.point s)
    (hb : P.dest (t.point m) b = t.point (s+l+1)) : PortRing P (l+3) := by
  let x (i : Fin (l+3)) := if i.val = l+2 then t.point m else t.point (s+i.val)
  let u (i : Fin (l+3)) := if i.val = 0 then P.port (t.point m) a else
    if i.val = l+2 then b else P.port (t.point (s+i.val-1)) (t.leave (s+i.val-1))
  let v (i : Fin (l+3)) := if i.val = l+2 then a else
    if i.val = l+1 then P.port (t.point m) b else t.leave (s+i.val)
  have inj : Function.Injective x := by
    intro i j he
    dsimp only [x] at he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    split at he <;> split at he
    · omega
    · have := t.distinct (le_refl m) (by omega) he
      omega
    · have := t.distinct (by omega) (le_refl m) he
      omega
    · have := t.distinct (by omega) (by omega) he
      omega
  have cyclic (i : Fin (l+3)) :
      P.dest (x i) (v i) = x (i+1) ∧ P.port (x i) (v i) = u (i+1) := by
    have hi := i.isLt
    have val : (i+1 : Fin (l+3)).val = (i.val+1) % (l+3) := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < l+3 by omega)]
    by_cases endPt : i.val = l+2
    · have h0 : (i+1 : Fin (l+3)).val = 0 := by rw [val,endPt]; exact Nat.mod_self _
      simpa [x,v,u,endPt,h0, (Fin.ext h0 : i+1 = 0)] using ha
    have inc : (i+1 : Fin (l+3)).val = i.val+1 := by rw [val,Nat.mod_eq_of_lt (by omega)]
    have nonz : (i+1 : Fin (l+3)) ≠ 0 := by
      intro hz
      have hh := congrArg Fin.val hz
      rw [inc] at hh
      exact Nat.succ_ne_zero _ hh
    by_cases lastPt : i.val = l+1
    · have h1 := P.returnBlock (t.point m) b
      have h2 := P.returnPort (t.point m) b
      rw [hb] at h1 h2
      simpa [x,v,u,endPt,lastPt,inc,nonz,Nat.add_assoc] using And.intro h1 h2
    · have h2 : i.val+1 ≠ l+2 := by omega
      have e := t.edge (s+i.val) (by omega)
      simpa [x,v,u,endPt,lastPt,inc,h2,nonz,Nat.add_assoc] using e
  exact ⟨x,u,v,inj,fun i ↦ (cyclic i).1,fun i ↦ (cyclic i).2⟩

private def fanAngles (s l : ℕ) (left right tip : ℕ) (i : Fin (l+3)) : ℕ :=
  if i.val=0 then left else if i.val=l+2 then tip else
    if i.val=l+1 then right else stepWidth (s+i.val)

private theorem intervalAngles {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (s l : ℕ) (a b : Fin 6) (hsm : s+l+1 < m)
    (ha : P.dest (t.point m) a = t.point s)
    (hb : P.dest (t.point m) b = t.point (s+l+1)) :
    let R := intervalRing t s l a b hsm ha hb
    ∀ i, aperture (R.u i) (R.v i) =
      fanAngles s l (aperture (P.port (t.point m) a) (t.leave s))
        (aperture (P.port (t.point (s+l)) (t.leave (s+l))) (P.port (t.point m) b))
        (aperture b a) i := by
  intro R i
  have hi := i.isLt
  dsimp only [R,intervalRing,fanAngles]
  by_cases z : i.val=0
  · simp [z]
  by_cases w : i.val=l+2
  · simp [z,w]
  by_cases y : i.val=l+1
  · simp [z,w,y, Nat.add_assoc]
  · simp only [z,w,y,if_false]
    have e : s+i.val-1+1 = s+i.val := by omega
    have h := t.pattern (s+i.val-1) (by omega)
    rwa [e] at h

private def marks (d x : ℕ) : ℕ := if x=d then 1 else 0

private def runCount (d s l : ℕ) := ∑ i : Fin l, marks d (stepWidth (s+i.val))

private def fanCount (d s l a b c : ℕ) :=
  runCount d (s+1) l + marks d a + marks d b + marks d c

private lemma fanSum (d s l a b c : ℕ) :
    (∑ i : Fin (l+3), marks d (fanAngles s l a b c i)) = fanCount d s l a b c := by
  unfold fanCount
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hj (i : Fin l) : fanAngles s l a b c i.succ.castSucc.castSucc =
      stepWidth (s+1+i.val) := by
    have hi := i.isLt
    simp only [fanAngles,Fin.val_castSucc,Fin.val_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  simp only [hj]
  unfold runCount
  have h0 : fanAngles s l a b c (0 : Fin (l+1)).castSucc.castSucc = a := by simp [fanAngles]
  have hb : fanAngles s l a b c (Fin.last (l+1)).castSucc = b := by simp [fanAngles]
  have hc : fanAngles s l a b c (Fin.last (l+2)) = c := by simp [fanAngles]
  rw [h0,hb,hc]
  omega

private lemma ringCount {B : Type} {P : PortGraph B} {s l a b c : ℕ} (R : PortRing P (l+3))
    (h : ∀ i, aperture (R.u i) (R.v i) = fanAngles s l a b c i) (d : ℕ) :
    (turnClass R.u R.v d).card = fanCount d s l a b c := by
  rw [← fanSum]
  simp only [turnClass, marks, ← h, Finset.sum_boole, Nat.cast_id]

private lemma runCount_one (s l : ℕ) : runCount 1 s l = l - ((s+l+2)/3 - (s+2)/3) :=
  countOnesInRun s l

private lemma runCount_two (s l : ℕ) : runCount 2 s l = (s+l+2)/3 - (s+2)/3 :=
  countTwosInRun s l

private lemma runCount_three (s l : ℕ) : runCount 3 s l = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold marks stepWidth
  split <;> rfl

private lemma runCount_succ (d s l : ℕ) :
    runCount d s (l+1) = runCount d s l + marks d (stepWidth (s+l)) := by
  unfold runCount
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem unitCount {I : Type} [Fintype I] (u v : I → Fin 6)
    (h : (turnClass u v 1).card = Fintype.card I) (i : I) : aperture (u i) (v i) = 1 := by
  have eq : turnClass u v 1 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
  exact (Finset.mem_filter.mp (show i ∈ turnClass u v 1 from eq ▸ Finset.mem_univ _)).2

private theorem singleCount {B : Type} {P : PortGraph B} {n m : ℕ}
    (R : PortRing P (n+3)) (s a : ℕ) (hs : m=s+n+2)
    (width : ∀ i, aperture (R.u i) (R.v i) =
      fanAngles s n a (stepWidth (m-1)) (stepWidth m) i)
    (d : ℕ) : (turnClass R.u R.v d).card = runCount d (s+1) (n+2) + marks d a := by
  rw [ringCount R width,fanCount,runCount_succ,runCount_succ]
  have h1 : m-1 = s+1+n := by omega
  have h2 : s+1+(n+1)=m := by omega
  rw [h1,h2]
  omega

private theorem singleOdd {B : Type} {P : PortGraph B} {m s l : ℕ}
    (R : PortRing P (l+3)) (a : ℕ) (hm : m=s+l+2)
    (width : ∀ i, aperture (R.u i) (R.v i) = fanAngles s l a (stepWidth (m-1)) (stepWidth m) i)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    (runCount 2 (s+1) (l+2) + marks 2 a)%2 = 1 := by
  have angle := width 0
  simp [fanAngles] at angle
  have apos : 1 ≤ a ∧ a ≤ 3 := by
    rw [← angle]
    exact (by decide : ∀ i j : Fin 6, i ≠ j → 1 ≤ aperture i j ∧ aperture i j ≤ 3) _ _
      (R.different (by omega) 0)
  have tol : marks 1 a + marks 2 a + marks 3 a = 1 := by
    obtain ⟨alo,ahi⟩ := apos
    interval_cases a <;> decide
  have c1 := singleCount R s a hm width 1
  have c2 := singleCount R s a hm width 2
  have c3 := singleCount R s a hm width 3
  rw [runCount_three, zero_add] at c3
  have win : runCount 1 (s+1) (l+2) + runCount 2 (s+1) (l+2) = l+2 ∧
      runCount 1 (s+1) (l+2) ≤ 2*runCount 2 (s+1) (l+2)+2 ∧
      2*runCount 2 (s+1) (l+2) ≤ runCount 1 (s+1) (l+2)+2 := by
    rw [runCount_one,runCount_two]
    omega
  by_contra hn
  have p := anglePower_of_periodic_path win.2.1 win.2.2 (Or.inl tol) (by omega) (by omega)
  have hbad := bad R (by omega)
  rw [c1,c2,c3] at hbad
  rcases p with p | ⟨h1,h2,h3,h4,h5⟩ | ex | ex
  · exact hbad p
  · have z : l=0 := by omega
    subst l
    apply no111 R
    apply unitCount
    simpa using (show (turnClass R.u R.v 1).card = 3 by omega)
  · omega
  · omega

private lemma singleBackOdd {B : Type} {P : PortGraph B} {m s : ℕ} (t : PortTrail P m)
    (a : Fin 6) (hs : s+1 < m) (ha : P.dest (t.point m) a = t.point s)
    (htip : aperture (P.port (t.point (m-1)) (t.leave (m-1))) a = stepWidth m)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    (runCount 2 (s+1) (m-s) + marks 2 (aperture (P.port (t.point m) a) (t.leave s)))%2=1 := by
  let l := m-s-2
  have hm : m=s+l+2 := by dsimp [l]; omega
  have he : m-1=s+l+1 := by omega
  let b := P.port (t.point (m-1)) (t.leave (m-1))
  have e := t.edge (m-1) (by omega)
  rw [show m-1+1=m by omega] at e
  have hb := P.returnBlock (t.point (m-1)) (t.leave (m-1))
  rw [e] at hb
  change P.dest (t.point m) b = t.point (m-1) at hb
  have hP := P.returnPort (t.point (m-1)) (t.leave (m-1))
  rw [e] at hP
  change P.port (t.point m) b = t.leave (m-1) at hP
  let R := intervalRing t s l a b (by omega) ha (hb.trans (congrArg t.point he))
  have width := intervalAngles t s l a b (by omega) ha (hb.trans (congrArg t.point he))
  have inner : aperture (P.port (t.point (s+l)) (t.leave (s+l))) (P.port (t.point m) b)
      = stepWidth (m-1) := by
    rw [hP,he]
    exact t.pattern (s+l) (by omega)
  rw [inner] at width
  have heq : aperture b a = stepWidth m := htip
  rw [heq] at width
  simpa [show m-s=l+2 by omega] using singleOdd R _ hm width bad no111

private def isTwoTurn (i j : Fin 6) : ℕ := if aperture i j = 2 then 1 else 0

private theorem oddTriple (a b c : Fin 6) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (isTwoTurn a b + isTwoTurn b c + isTwoTurn c a) % 2 = 1 := by
  exact (by decide : ∀ a b c : Fin 6, a ≠ b → b ≠ c → c ≠ a →
    (isTwoTurn a b + isTwoTurn b c + isTwoTurn c a) % 2 = 1) a b c hab hbc hca

private lemma doubleBackEven {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (E : BackEdges t) (l : ℕ) (hl : E.j = E.i+l+1)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False) :
    let L := aperture (P.port (t.point m) E.a) (t.leave E.i)
    let H := aperture (P.port (t.point (E.i+l)) (t.leave (E.i+l))) (P.port (t.point m) E.b)
    (fanCount 2 E.i l L H 2)%2=0 := by
  intro L H
  have h₁ := E.lt
  have h₂ := E.inner
  let x := P.port (t.point (E.i+l)) (t.leave (E.i+l))
  let y := t.leave E.j
  let z := P.port (t.point m) E.b
  have hed := t.edge (E.i+l) (by omega)
  rw [← hl] at hed
  have dx : P.dest (t.point E.j) x = t.point (E.i+l) := by
    have h := P.returnBlock (t.point (E.i+l)) (t.leave (E.i+l))
    rwa [hed] at h
  have dy := t.edge E.j (by omega)
  have dz : P.dest (t.point E.j) z = t.point m := by
    have h := P.returnBlock (t.point m) E.b
    rwa [← E.closeB] at h
  have xy : x ≠ y := by
    intro he
    rw [he, dy] at dx
    have := t.distinct (by omega) (by omega) dx
    omega
  have yz : y ≠ z := by
    intro he
    rw [← he, dy] at dz
    have := t.distinct (by omega) (by omega) dz
    omega
  have zx : z ≠ x := by
    intro he
    rw [he, dx] at dz
    have := t.distinct (by omega) (by omega) dz
    omega
  have tab := oddTriple x y z xy yz zx
  have width : aperture x y = stepWidth E.j := by
    have h := t.pattern (E.i+l) (by omega)
    rwa [← hl] at h
  have qa := singleBackOdd t E.a (by omega) E.closeA.symm E.widthA bad no111
  have qb := singleBackOdd t E.b h₂ E.closeB.symm E.widthB bad no111
  change (runCount 2 (E.i+1) (m-E.i) + marks 2 L)%2=1 at qa
  change (runCount 2 (E.j+1) (m-E.j) + marks 2 (aperture z y))%2=1 at qb
  have sym (a b : Fin 6) : aperture a b = aperture b a := min_comm _ _
  change (marks 2 (aperture x y) + marks 2 (aperture y z) + marks 2 (aperture z x))%2=1 at tab
  rw [width,sym y z,sym z x] at tab
  change (marks 2 (stepWidth E.j) + marks 2 (aperture z y) + marks 2 H)%2=1 at tab
  rw [runCount_two] at qa qb
  rw [fanCount, runCount_two]
  have h : (E.i+1+(m-E.i)+2)/3=(E.j+1+(m-E.j)+2)/3 := by congr 1; omega
  rw [h] at qa
  have count : (E.j+1+2)/3 = (E.i+1+l+2)/3 + marks 2 (stepWidth E.j) := by
    by_cases he : E.j % 3 = 0 <;> simp [marks,stepWidth,he] <;> omega
  have m₂ : marks 2 2 = 1 := rfl
  rw [m₂]
  omega


private def PortGraph.join {B : Type} (P : PortGraph B) (x y : B) : Prop :=
  ∃ i, P.dest x i = y

private noncomputable def PortGraph.dir {B : Type} (P : PortGraph B) (x y : B) : Fin 6 :=
  open Classical in if h : P.join x y then h.choose else 0

private noncomputable def PortGraph.turn {B : Type} (P : PortGraph B) (x y z : B) : ℕ :=
  aperture (P.dir y x) (P.dir y z)

private theorem PortGraph.dir_dest {B : Type} (P : PortGraph B) (x : B) (i : Fin 6) :
    P.dir x (P.dest x i) = i := by
  have h : P.join x (P.dest x i) := ⟨i, rfl⟩
  rw [PortGraph.dir, dif_pos h]
  exact P.separate _ h.choose_spec

private theorem PortGraph.dest_dir {B : Type} (P : PortGraph B) {x y : B} (h : P.join x y) :
    P.dest x (P.dir x y) = y := by
  obtain ⟨i,rfl⟩ := h
  rw [P.dir_dest]

private theorem PortGraph.port_dir {B : Type} (P : PortGraph B) {x y : B} (h : P.join x y) :
    P.port x (P.dir x y) = P.dir y x := by
  obtain ⟨i,rfl⟩ := h
  rw [P.dir_dest]
  have eq := P.dir_dest (P.dest x i) (P.port x i)
  rw [P.returnBlock] at eq
  exact eq.symm

private theorem orderedRing {B : Type} (P : PortGraph B) {n : ℕ} [NeZero n]
    (x : Fin n → B) (nd : Function.Injective x) (join : ∀ i, P.join (x i) (x (i+1))) :
    ∃ R : PortRing P n, R.pos = x ∧
      ∀ i, aperture (R.u i) (R.v i) = P.turn (x (i-1)) (x i) (x (i+1)) := by
  refine ⟨⟨x, fun i ↦ P.dir (x i) (x (i-1)), fun i ↦ P.dir (x i) (x (i+1)), nd,
    fun i ↦ P.dest_dir (join i), ?_⟩, rfl, fun _ ↦ rfl⟩
  intro i
  simpa only [add_sub_cancel_right] using P.port_dir (join i)

private structure PortMotion {B : Type} (P : PortGraph B) where
  f : B → B
  inj : Function.Injective f
  join : ∀ {x y}, P.join x y → P.join (f x) (f y)
  turn : ∀ {x y z}, P.join y x → P.join y z →
    P.turn (f x) (f y) (f z) = P.turn x y z

private theorem sumTurnClasses {I : Type} [Fintype I] (u v : I → Fin 6) (h : ∀ i, u i ≠ v i) :
    (turnClass u v 1).card + (turnClass u v 2).card + (turnClass u v 3).card = Fintype.card I := by
  classical
  have hsum i : (if aperture (u i) (v i) = 1 then 1 else 0) +
      (if aperture (u i) (v i) = 2 then 1 else 0) + (if aperture (u i) (v i) = 3 then 1 else 0)
      = (1 : ℕ) :=
    (by decide : ∀ a b : Fin 6, a ≠ b → (if aperture a b = 1 then 1 else 0) +
      (if aperture a b = 2 then 1 else 0) + (if aperture a b = 3 then 1 else 0) = (1 : ℕ))
      (u i) (v i) (h i)
  have e := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hsum i)
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ, turnClass] using e

private theorem midpointTurns {I : Type} [Fintype I] (u v : I → Fin 6) (h : ∀ i, u i ≠ v i)
    (hq : 1 ≤ (turnClass u v 2).card) (he : (turnClass u v 2).card % 2 = 0) :
    ∃ which : I → Bool,
      (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = 4*Fintype.card I := by
  let p := (turnClass u v 1).card
  let q := (turnClass u v 2).card
  let r := (turnClass u v 3).card
  have hs : p+q+r = Fintype.card I := sumTurnClasses u v h
  change 1 ≤ q at hq
  change q%2 = 0 at he
  obtain ⟨w, len⟩ := chooseTurns u v h (a := p/2) (b := q/2+p%2)
    (show p/2 ≤ p by omega) (show q/2 + p%2 ≤ q by omega)
  refine ⟨w, len.trans ?_⟩
  change 2*p + 3*q + 4*r + 4*(p/2) + 2*(q/2+p%2) = _
  omega

private theorem costAtTurn : ∀ a b : Fin 6, a ≠ b → ∀ t : Bool,
    (if turnRev a b t then (a-b).val else (b-a).val) + 1 =
       if t then 7 - aperture a b else 1 + aperture a b := by decide

private theorem outerTurnCost (sw : Bool) (inside : ℕ) (sz : inside=4 ∨ inside=6) :
    let ds : Fin 6 → ℕ := ![if sw then 3 else 1,2,if sw then 1 else 3,1,2,3]
    let longs : Fin 6 → Bool := ![!sw,false,sw,true,decide (inside=4),false]
    inside + ∑ i, (if longs i then 7-ds i else 1+ds i) = 32 := by
  rcases sz with rfl | rfl <;> cases sw <;> decide

private theorem adjacentTurnCost : ∀ (p q z : Fin 6) (l m r : ℕ),
    l+m+r=4 → (l=1 ∨ l=2) → (m=1 ∨ m=2) → (r=1 ∨ r=2) →
    p ≠ q → aperture z p = l → aperture z q = r →
    (m=2 ∧ aperture p q=2) ∨ (m=1 ∧ (aperture p q=1 ∨ aperture p q=3)) := by
  intro p q z l m r hl h1 h2 h3 hp hzp hzq
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    try omega
  all_goals
    revert hp hzp hzq
    revert p q z
    decide


private lemma joinedBack {B : Type} {P : PortGraph B} {a b : B} (hab : P.join a b) :
    P.join b a := by
  obtain ⟨i,rfl⟩ := hab
  exact ⟨_,P.returnBlock a i⟩

private lemma portsApart {B : Type} {P : PortGraph B} {a b : B} (hab : P.join a b) : a ≠ b := by
  obtain ⟨i,rfl⟩ := hab
  exact (P.newBlock a i).symm

private lemma turnFlip {B : Type} (P : PortGraph B) (a b c : B) :
    P.turn a b c = P.turn c b a := min_comm _ _

private lemma straightTwo {B : Type} {P : PortGraph B} {a b c d : B}
    (h3 : P.turn a b c = 3) (h2 : P.turn c b d = 2) : P.turn a b d = 1 :=
  (by decide : ∀ i j k : Fin 6, aperture i j = 3 → aperture j k = 2 → aperture i k = 1) _ _ _ h3 h2

private theorem noPortTriangle {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    {a b c : B} (ab : P.join a b) (bc : P.join b c) (ca : P.join c a)
    (atB : P.turn a b c = 3) (atC : P.turn b c a = 2) (atA : P.turn c a b = 2) :
    False := by
  classical
  have ba := joinedBack ab
  have cb := joinedBack bc
  obtain ⟨M, mb, ma⟩ := trans b c (P.dir b a) (P.dir c b)
  rw [P.dest_dir ba, P.dest_dir cb] at ma
  let d := M.f c
  have cd : P.join c d := mb ▸ M.join bc
  have db : P.join d b := ma ▸ M.join ca
  have atC' : P.turn b c d = 3 := by
    simpa only [ma, mb, d] using (M.turn ba bc).trans atB
  have atD : P.turn c d b = 2 := by
    simpa only [ma, mb, d] using (M.turn cb ca).trans atC
  have atB' : P.turn d b c = 2 := by
    simpa only [ma, mb, d] using (M.turn (joinedBack ca) ab).trans atA
  have ad : a ≠ d := by
    intro e
    rw [← e] at atC'
    omega
  have w1 : P.turn a b d = 1 := straightTwo atB ((turnFlip P c b d).trans atB')
  have w3 : P.turn d c a = 1 := straightTwo ((turnFlip P d c b).trans atC') atC
  let x : Fin 4 → B := ![a,b,d,c]
  have inj : Function.Injective x := by
    have ab' := portsApart ab
    have bc' := portsApart bc
    have ca' := portsApart ca
    have cd' := portsApart cd
    have db' := portsApart db
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [x] at eq ⊢ <;> tauto
  have edges (i : Fin 4) : P.join (x i) (x (i+1)) := by
    fin_cases i
    · exact ab
    · exact joinedBack db
    · exact joinedBack cd
    · exact ca
  obtain ⟨R, _, coeff⟩ := orderedRing P x inj edges
  have width (i : Fin 4) : aperture (R.u i) (R.v i) = (![2,1,2,1] : Fin 4 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact atA
    · exact w1
    · exact (turnFlip P b d c).trans atD
    · exact w3
  have count : (turnClass R.u R.v 2).card = 2 := by
    simp only [turnClass, width]
    decide
  exact no4 R (by omega) (by omega)

private theorem joinFlip {B : Type} {P : PortGraph B} {x y : B} (e : P.join x y) : P.join y x := by
  obtain ⟨i,rfl⟩ := e
  exact ⟨P.port x i,P.returnBlock x i⟩

private structure SpokeFace {B : Type} (P : PortGraph B) (t a b z d c : B) : Prop where
  simple : [t,a,b,z,d,c].Nodup
  ta : P.join t a
  ab : P.join a b
  bz : P.join b z
  zd : P.join z d
  dc : P.join d c
  ct : P.join c t
  tip : P.turn a t c = 2
  leftStraight : P.turn t a b = 3
  rightStraight : P.turn t c d = 3
  widths :
    let l := P.turn a b z
    let m := P.turn b z d
    let r := P.turn z d c
    (l=1 ∨ l=2) ∧ (m=1 ∨ m=2) ∧ (r=1 ∨ r=2) ∧ l+m+r=4


private theorem SpokeFace.move {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P) :
    SpokeFace P (g.f t) (g.f a) (g.f b) (g.f z) (g.f d) (g.f c) := by
  refine ⟨s.simple.map g.inj, g.join s.ta, g.join s.ab, g.join s.bz, g.join s.zd,
    g.join s.dc, g.join s.ct, (g.turn s.ta (joinFlip s.ct)).trans s.tip,
    (g.turn (joinFlip s.ta) s.ab).trans s.leftStraight,
    (g.turn s.ct (joinFlip s.dc)).trans s.rightStraight, ?_⟩
  simp only [g.turn (joinFlip s.ab) s.bz, g.turn (joinFlip s.bz) s.zd,
    g.turn (joinFlip s.zd) s.dc]
  exact s.widths

private theorem oppositeIsUnique {B : Type} {P : PortGraph B} {t a b d : B}
    (hb : P.join a b) (hd : P.join a d) (h1 : P.turn t a b=3) (h2 : P.turn t a d=3) :
    b = d := by
  have tab : ∀ u v w : Fin 6, aperture u v=3 → aperture u w=3 → v=w := by decide
  have e := tab _ _ _ h1 h2
  exact (P.dest_dir hb).symm.trans ((congrArg (P.dest a) e).trans (P.dest_dir hd))

private def orbitTriple {B : Type} (f : B → B) (x : B) : Fin 3 → B := ![x,f x,f (f x)]

private theorem orbitTriple_next {B : Type} (f : B → B) (x : B) (h3 : f (f (f x))=x) :
    ∀ i : Fin 3, f (orbitTriple f x i) = orbitTriple f x (i+1) := by
  intro i
  fin_cases i <;> first | rfl | exact h3

private theorem rotateFace {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P) (gt : g.f t=t)
    (ga : g.f a=c) (ga₃ : g.f (g.f (g.f a))=a) :
    g.f b = d ∧ g.f (g.f (g.f b))=b ∧
    ∀ i : Fin 3, SpokeFace P t (orbitTriple g.f a i) (orbitTriple g.f b i)
      (orbitTriple g.f z i) (orbitTriple g.f b (i+1)) (orbitTriple g.f a (i+1)) := by
  have img := s.move g
  rw [gt,ga] at img
  have gb : g.f b = d := oppositeIsUnique img.ab (joinFlip s.dc) img.leftStraight s.rightStraight
  have img₃ := ((s.move g).move g).move g
  rw [gt,ga₃] at img₃
  simp only [gt] at img₃
  have gb₃ : g.f (g.f (g.f b))=b := oppositeIsUnique img₃.ab s.ab img₃.leftStraight s.leftStraight
  refine ⟨gb,gb₃,?_⟩
  intro i
  fin_cases i
  · change SpokeFace P t a b z (g.f b) (g.f a)
    rwa [gb,ga]
  · change SpokeFace P t (g.f a) (g.f b) (g.f z) (g.f (g.f b)) (g.f (g.f a))
    simpa only [gt,gb,ga] using s.move g
  · change SpokeFace P t (g.f (g.f a)) (g.f (g.f b)) (g.f (g.f z)) b a
    have img₂ := (s.move g).move g
    rw [← ga,← gb,ga₃,gb₃] at img₂
    simpa only [gt] using img₂

private theorem SpokeFace.flipTurn {B : Type} (P : PortGraph B) (x y z : B) :
    P.turn x y z = P.turn z y x := min_comm _ _

private theorem frameOuter {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c)
    (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a)
    (g : PortMotion P) (gz : g.f z=z') (ge : g.f e=a) (gw : g.f w=b)
    (hn : z ≠ e) (hr : z ≠ w) (hz : z ≠ z') :
    [t,a,b,z,d,z',w,e].Nodup := by
  have hza : z' ≠ a := by rw [← gz,← ge]; exact g.inj.ne hn
  have hzb : z' ≠ b := by rw [← gz,← gw]; exact g.inj.ne hr
  have h := s.simple
  have h' := s'.simple
  have h'' := s''.simple
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h h' h'' ⊢
  grind

private theorem frameOuterEdges {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c) (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a) :
    let v : Fin 8 → B := ![t,a,b,z,d,z',w,e]
    ∀ i, P.join (v i) (v (i+1)) := by
  intro v i
  fin_cases i <;> first | exact s.ta | exact s.ab | exact s.bz | exact s.zd | exact s'.bz | exact s'.zd | exact s'.dc | exact joinFlip s''.ta

private theorem frameOuterAngles {B : Type} {P : PortGraph B}
    {t a b z d c e w z' z'' : B}
    (s : SpokeFace P t a b z d c) (s' : SpokeFace P t c d z' w e)
    (s'' : SpokeFace P t e w z'' b a)
    (g : PortMotion P) (ga : g.f a = c) (gb : g.f b = d) (gz : g.f z = z')
    (gd : g.f d=w) (gc : g.f c=e) :
    let v : Fin 8 → B := ![t,a,b,z,d,z',w,e]
    let ds : Fin 8 → ℕ := ![2,3,P.turn a b z,P.turn b z d,
      P.turn z d z',P.turn b z d,P.turn z d c,3]
    ∀ i, P.turn (v (i-1)) (v i) (v (i+1)) = ds i := by
  intro v ds i
  have mid := g.turn (joinFlip s.bz) s.zd
  have right := g.turn (joinFlip s.zd) s.dc
  rw [gb,gz,gd] at mid
  rw [gz,gd,gc] at right
  fin_cases i <;> first | exact s''.tip | exact s.leftStraight | rfl | exact mid | exact right | exact (SpokeFace.flipTurn _ _ _ _).trans s'.rightStraight

private structure SpokeHub {B : Type} (P : PortGraph B) (t z : B) (ns rs : Fin 3 → B) : Prop where
  core : [t,ns 0,rs 0,ns 1,rs 1,ns 2,rs 2,z].Nodup
  edge1 : ∀ i, P.join t (ns i)
  edge2 : ∀ i, P.join (ns i) (rs i)
  edge3 : ∀ i, P.join (rs i) z
  firstAngle : ∀ i, P.turn t (ns i) (rs i) = 3
  secondAngle : ∀ i, P.turn (ns i) (rs i) z = 1
  rootAngle : ∀ i, P.turn (ns i) t (ns (i+1))=2
  endAngle : ∀ i, P.turn (rs i) z (rs (i+1))=2

private theorem makeHub {B : Type} {P : PortGraph B} {t z : B} {ns rs : Fin 3 → B}
    (f : ∀ i : Fin 3, SpokeFace P t (ns i) (rs i) z (rs (i+1)) (ns (i+1)))
    (g : PortMotion P) (gz : g.f z=z)
    (gn : ∀ i, g.f (ns i)=ns (i+1)) (gr : ∀ i, g.f (rs i)=rs (i+1)) :
    SpokeHub P t z ns rs := by
  have l m := (f m).widths
  have equal (i : Fin 3) : P.turn (ns i) (rs i) z = P.turn z (rs (i+1)) (ns (i+1)) := by
    have h := g.turn (joinFlip (f i).ab) (f i).bz
    rw [gn,gr,gz] at h
    exact h.symm.trans (SpokeFace.flipTurn _ _ _ _)
  have ends i : P.turn (ns i) (rs i) z = 1 ∧ P.turn (rs i) z (rs (i+1)) = 2 := by
    have h := l i
    have he := equal i
    dsimp only at h
    omega
  refine ⟨?_,fun i ↦ (f i).ta,fun i ↦ (f i).ab,fun i ↦ (f i).bz,
    fun i ↦ (f i).leftStraight,fun i ↦ (ends i).1,fun i ↦ (f i).tip,fun i ↦ (ends i).2⟩
  have h0 := (f 0).simple
  have h1 := (f 1).simple
  have h2 := (f 2).simple
  change [t, ns 0, rs 0, z, rs 1, ns 1].Nodup at h0
  change [t, ns 1, rs 1, z, rs 2, ns 2].Nodup at h1
  change [t, ns 2, rs 2, z, rs 0, ns 0].Nodup at h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h0 h1 h2 ⊢
  grind

private theorem firstLayerCollision {B : Type} {P : PortGraph B} {t : B} {n r : Fin 3 → B}
    (s : ∀ i : Fin 3, SpokeFace P t (n i) (r i) (n (i+2)) (r (i+1)) (n (i+1))) :
    t ≠ r 0 ∧ ∀ i : Fin 3, P.join t (n i) ∧ P.join (n i) (r 0) ∧
      P.turn (n i) t (n (i+1))=2 := by
  refine ⟨?_,fun i ↦ ⟨(s i).ta,?_,(s i).tip⟩⟩
  · have h := (s 0).simple
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.1.2.1
  · fin_cases i
    · exact (s 0).ab
    · exact (s 2).zd
    · exact joinFlip (s 0).bz

private theorem secondLayerCollision {B : Type} {P : PortGraph B} {t : B} {n r : Fin 3 → B}
    (s : ∀ i : Fin 3, SpokeFace P t (n i) (r i) (r (i+2)) (r (i+1)) (n (i+1)))
    (g : PortMotion P) (gr : ∀ i, g.f (r i)=r (i+1)) :
    ∃ d : ℕ, (d=1 ∨ d=2) ∧ ∀ i : Fin 3, P.join (r i) (r (i+1)) ∧
      P.turn (r (i+1)) (r i) (r (i+2)) = d := by
  let d := P.turn (r 1) (r 0) (r 2)
  have hw := (s 1).widths
  have dsmall : d=1 ∨ d=2 := hw.2.1
  have edge (i : Fin 3) : P.join (r i) (r (i+1)) := by
    fin_cases i <;> first | exact (s 1).zd | exact (s 2).zd | exact (s 0).zd | exact joinFlip (s 1).zd | exact joinFlip (s 2).zd | exact joinFlip (s 0).zd
  refine ⟨d,dsmall,fun i ↦ ⟨edge i,?_⟩⟩
  have h := g.turn (edge 0) (joinFlip (edge 2))
  change P.turn (g.f (r 1)) (g.f (r 0)) (g.f (r 2)) = d at h
  rw [gr,gr,gr] at h
  have h' := g.turn (edge 1) (joinFlip (edge 0))
  change P.turn (g.f (r 2)) (g.f (r 1)) (g.f (r 0)) = P.turn (r 2) (r 1) (r 0) at h'
  rw [gr,gr,gr] at h'
  fin_cases i <;> first | rfl | exact h | exact h'.trans h

private def ThreePaths {B : Type} (P : PortGraph B) : Prop :=
  ∃ t u : B, t ≠ u ∧ ∃ n : Fin 3 → B, ∀ i : Fin 3,
    P.join t (n i) ∧ P.join (n i) u ∧ P.turn (n i) t (n (i+1))=2

private def UniformTri {B : Type} (P : PortGraph B) : Prop :=
  ∃ (r : Fin 3 → B) (d : ℕ), (d=1 ∨ d=2) ∧
    ∀ i : Fin 3, P.join (r i) (r (i+1)) ∧ P.turn (r (i+1)) (r i) (r (i+2))=d

private def ShortOuter {B : Type} (P : PortGraph B) : Prop :=
  ∃ (v : Fin 8 → B) (l m j r : ℕ), Function.Injective v ∧ (∀ i, P.join (v i) (v (i+1))) ∧
    (l=1 ∨ l=2) ∧ (r=1 ∨ r=2) ∧ (l+m+r=4) ∧
    ((m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3))) ∧
    ∀ i, P.turn (v (i-1)) (v i) (v (i+1)) = (![2,3,l,m,j,m,r,3] : Fin 8 → ℕ) i

private theorem completeFan {B : Type} {P : PortGraph B} {t a b z d c : B}
    (s : SpokeFace P t a b z d c) (g : PortMotion P)
    (gt : g.f t=t) (ga : g.f a=c) (ga₃ : g.f (g.f (g.f a))=a)
    (no4 : ¬ ThreePaths P) (noTri : ¬ UniformTri P) (no8 : ¬ ShortOuter P) :
    g.f z=z ∧ g.f b=d ∧ g.f (g.f (g.f b))=b ∧
      SpokeHub P t z (orbitTriple g.f a) (orbitTriple g.f b) := by
  obtain ⟨gb,gb₃,faces⟩ := rotateFace s g gt ga ga₃
  let n := orbitTriple g.f a
  let r := orbitTriple g.f b
  have f (i : Fin 3) : SpokeFace P t (n i) (r i) (orbitTriple g.f z i) (r (i+1)) (n (i+1)) :=
    faces i
  have fn := orbitTriple_next g.f a ga₃
  have fr := orbitTriple_next g.f b gb₃
  have negN : z ≠ n 2 := by
    intro eq
    have h (i : Fin 3) : orbitTriple g.f z i=n (i+2) := by
      fin_cases i
      · exact eq
      · change g.f z = a
        rw [eq]
        exact ga₃
      · change g.f (g.f z) = g.f a
        rw [eq]
        exact congrArg g.f ga₃
    have inc := firstLayerCollision (fun i ↦ h i ▸ f i)
    exact no4 ⟨t,r 0,inc.1,n,inc.2⟩
  have negR : z ≠ r 2 := by
    intro eq
    have h (i : Fin 3) : orbitTriple g.f z i=r (i+2) := by
      fin_cases i
      · exact eq
      · change g.f z = b
        rw [eq]
        exact gb₃
      · change g.f (g.f z) = g.f b
        rw [eq]
        exact congrArg g.f gb₃
    have inc := secondLayerCollision (fun i ↦ h i ▸ f i) g fr
    exact noTri ⟨r,inc⟩
  have fixed : g.f z=z := by
    by_contra hn
    let v : Fin 8 → B := ![t,n 0,r 0,z,r 1,g.f z,r 2,n 2]
    have simpF := frameOuter (f 0) (f 1) (f 2) g rfl ga₃ gb₃ negN negR (Ne.symm hn)
    have inj : Function.Injective v := by
      have hn' : (List.ofFn v).Nodup := by exact simpF
      exact List.nodup_ofFn.mp hn'
    let l := P.turn (n 0) (r 0) z
    let m := P.turn (r 0) z (r 1)
    let q := P.turn z (r 1) (n 1)
    let j := P.turn z (r 1) (g.f z)
    have h := (f 0).widths
    have hl : l=1 ∨ l=2 := h.1
    have hm : m=1 ∨ m=2 := h.2.1
    have hq : q=1 ∨ q=2 := h.2.2.1
    have hsum : l+m+q=4 := h.2.2.2
    have htarget : (m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3)) := by
      have tab : ∀ p u v : Fin 6, u ≠ v →
          ((aperture p u=1 ∧ aperture p v=1) → aperture u v=2) ∧
          ((aperture p u+aperture p v=3) → aperture u v=1 ∨ aperture u v=3) := by decide
      have hd : P.dir (r 1) z ≠ P.dir (r 1) (g.f z) := by
        intro eq
        apply hn
        have hh := congrArg (P.dest (r 1)) eq
        exact (P.dest_dir (f 1).bz).symm.trans (hh.symm.trans (P.dest_dir (joinFlip (f 0).zd)))
      have hb := tab (P.dir (r 1) (n 1)) _ _ hd
      have q' : aperture (P.dir (r 1) (n 1)) (P.dir (r 1) z) = q :=
        SpokeFace.flipTurn _ _ _ _
      have l' : aperture (P.dir (r 1) (n 1)) (P.dir (r 1) (g.f z)) = l :=
        g.turn (joinFlip (f 0).ab) (f 0).bz
      change ((_=1 ∧ _=1) → j=2) ∧ (_+_=3 → j=1 ∨ j=3) at hb
      rw [q',l'] at hb
      rcases hm with hm | hm
      · exact Or.inr ⟨hm,hb.2 (by omega)⟩
      · exact Or.inl ⟨hm,hb.1 ⟨by omega, by omega⟩⟩
    apply no8
    exact ⟨v,l,m,j,q,inj, frameOuterEdges (f 0) (f 1) (f 2),hl,hq,hsum,htarget,
      frameOuterAngles (f 0) (f 1) (f 2) g rfl rfl rfl rfl rfl⟩
  refine ⟨fixed,gb,gb₃,makeHub (fun i ↦ ?_) g fixed fn fr⟩
  have e : orbitTriple g.f z i=z := by fin_cases i <;> simp [orbitTriple,fixed]
  exact e ▸ f i

private theorem fixedTurnDirections {I : Type} [Fintype I] (u v : I → Fin 6)
    (ds : I → ℕ) (longs : I → Bool) (angles : ∀ i, aperture (u i) (v i) = ds i)
    (pos : ∀ i, 0 < ds i) (n : ℕ)
    (arithmetic : (∑ i, (if longs i then 7 - ds i else 1 + ds i)) = n) :
    ∃ which : I → Bool, (∑ i, ((if which i then (u i-v i).val else (v i-u i).val) + 1)) = n := by
  refine ⟨fun i ↦ turnRev (u i) (v i) (longs i), ?_⟩
  have h i : u i ≠ v i := by
    intro eq
    have hh := angles i
    rw [eq] at hh
    simp [aperture] at hh
    exact (Nat.ne_of_gt (pos i)) hh.symm
  have hf i := costAtTurn (u i) (v i) (h i) (longs i)
  simp only [hf,angles]
  exact arithmetic

private def firstOuterAngles (l m j r : ℕ) : Fin 8 → ℕ := ![2,3,l,m,j,m,r,3]
private def firstOuterLong (m j : ℕ) : Fin 8 → Bool :=
  ![decide (m=1 ∧ j=1),false,decide (m=2),decide (m=1),false,decide (m=1),decide (m=2),false]

private theorem firstOuterSpec (l m j r : ℕ) (hl : l=1 ∨ l=2) (hr : r=1 ∨ r=2)
    (hst : l+m+r=4) (hj : (m=2 ∧ j=2) ∨ (m=1 ∧ (j=1 ∨ j=3))) :
    (∀ i, 0 < firstOuterAngles l m j r i) ∧
    (∑ i, (if firstOuterLong m j i then 7-firstOuterAngles l m j r i
      else 1+firstOuterAngles l m j r i)) = 32 := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,(rfl|rfl)⟩ <;> first | omega | decide

private theorem secondOuterSpec :
    let ds : Fin 8 → ℕ := ![2,3,2,1,2,1,2,3]
    let longs : Fin 8 → Bool := ![false,false,false,true,false,true,false,false]
    (∀ i, 0 < ds i) ∧ (∑ i, (if longs i then 7-ds i else 1+ds i)) = 32 := by decide

private lemma cornerTransport {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    {t a c t' a' c' : B} (ta : P.join t a) (tc : P.join t c)
    (ta' : P.join t' a') (tc' : P.join t' c')
    (ap : P.turn a t c = 2) (ap' : P.turn a' t' c' = 2) :
    ∃ M : PortMotion P, M.f t=t' ∧
      ((M.f a=a' ∧ M.f c=c') ∨ (M.f a=c' ∧ M.f c=a')) := by
  have tab : ∀ i j : Fin 6, aperture i j=2 → ∃ k, aperture i k=1 ∧ aperture j k=1 := by decide
  obtain ⟨k,hk₁,hk₂⟩ := tab _ _ ap
  obtain ⟨q,hq₁,hq₂⟩ := tab _ _ ap'
  obtain ⟨M,mt,mk⟩ := trans t t' k q
  have he : P.join t (P.dest t k) := ⟨k,rfl⟩
  have key (x) (h : P.join t x) (hx : aperture (P.dir t x) k=1) :
      aperture (P.dir t' (M.f x)) q=1 := by
    have T := M.turn h he
    rw [mt,mk] at T
    simpa only [PortGraph.turn,P.dir_dest,hx] using T
  have pa := key a ta hk₁
  have pc := key c tc hk₂
  have ha : P.join t' (M.f a) := mt ▸ M.join ta
  have hc : P.join t' (M.f c) := mt ▸ M.join tc
  have tt := M.turn ta tc
  rw [mt, ap] at tt
  have cases : ∀ i j k l q : Fin 6, aperture i j=2 → aperture k l=2 →
      aperture i q=1 → aperture j q=1 → aperture k q=1 → aperture l q=1 →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by decide
  refine ⟨M,mt,?_⟩
  rcases cases _ _ _ _ _ tt ap' pa pc hq₁ hq₂ with ⟨e,f⟩|⟨e,f⟩
  · left
    exact ⟨(P.dest_dir ha).symm.trans ((congrArg _ e).trans (P.dest_dir ta')),
      (P.dest_dir hc).symm.trans ((congrArg _ f).trans (P.dest_dir tc'))⟩
  · right
    exact ⟨(P.dest_dir ha).symm.trans ((congrArg _ e).trans (P.dest_dir tc')),
      (P.dest_dir hc).symm.trans ((congrArg _ f).trans (P.dest_dir ta'))⟩

private lemma SpokeFace.reverse {B : Type} {P : PortGraph B} {t a b z d c : B}
    (F : SpokeFace P t a b z d c) : SpokeFace P t c d z b a := by
  have nd := F.simple
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil,and_true] at nd
  refine ⟨?_,joinFlip F.ct,joinFlip F.dc,joinFlip F.zd,joinFlip F.bz,joinFlip F.ab,
    joinFlip F.ta,(turnFlip _ _ _ _).trans F.tip,F.rightStraight,F.leftStraight,?_⟩
  · simp_all [List.nodup_cons, List.mem_cons, not_or, ne_comm]
  · have h := F.widths
    dsimp only at h ⊢
    rw [turnFlip P c d z, turnFlip P d z b,turnFlip P z b a]
    exact ⟨h.2.2.1,h.2.1,h.1,by omega⟩

private theorem transferFace {B : Type} (P : PortGraph B)
    (trans : ∀ (s t : B) (i j : Fin 6), ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j)
    {t a b z d c t' a' c' : B} (F : SpokeFace P t a b z d c)
    (ta' : P.join t' a') (tc' : P.join t' c') (ap' : P.turn a' t' c'=2) :
    ∃ b' z' d', SpokeFace P t' a' b' z' d' c' := by
  obtain ⟨M,mt,h⟩ := cornerTransport P trans F.ta (joinFlip F.ct) ta' tc' F.tip ap'
  have F' := F.move M
  rw [mt] at F'
  rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] at F'
  · exact ⟨_,_,_,F'⟩
  · exact ⟨_,_,_,F'.reverse⟩

private theorem pointRotation {B : Type} (P : PortGraph B)
    (rot : ∀ s : B, ∃ M : PortMotion P, M.f s=s ∧
      (∀ i, M.f (P.dest s i)=P.dest s (i+2)) ∧ ∀ y, M.f (M.f (M.f y))=y)
    {t a c : B} (ta : P.join t a) (tc : P.join t c) (turn : P.turn a t c=2) :
    ∃ M : PortMotion P, M.f t=t ∧ M.f a=c ∧ ∀ y, M.f (M.f (M.f y))=y := by
  obtain ⟨i,rfl⟩ := ta
  obtain ⟨j,rfl⟩ := tc
  simp only [PortGraph.turn,P.dir_dest] at turn
  obtain ⟨M,mt,mi,cycle⟩ := rot t
  rcases (by decide : ∀ i j : Fin 6, aperture i j=2 → i+2=j ∨ i+2+2=j) i j turn with e|e
  · exact ⟨M,mt,e ▸ mi i,cycle⟩
  · let N : PortMotion P := {
      f := fun y ↦ M.f (M.f y)
      inj := M.inj.comp M.inj
      join := fun h ↦ M.join (M.join h)
      turn := fun h k ↦ (M.turn (M.join h) (M.join k)).trans (M.turn h k) }
    exact ⟨N,by simp [N,mt],by simp [N,mi,e], fun y ↦ (cycle _).trans (cycle y)⟩

private def crossArcOK (a b c d : Fin 6) (sw x y : Bool) : Bool :=
  let l := arcList a (if sw then c else d) x
  let r := arcList (if sw then d else c) b y
  l.all (fun z ↦ !r.contains z) && (l.length+r.length == 4 || l.length+r.length == 6)

set_option maxHeartbeats 800000 in
private theorem crossArcs : ∀ a b c d : Fin 6,
    a ≠ c → b ≠ d → a.val%2=c.val%2 → b.val%2=d.val%2 → a.val%2 ≠ b.val%2 →
    ∃ sw x y : Bool, crossArcOK a b c d sw x y = true := by
  decide

private theorem crossArcsSpec (a b c d : Fin 6) (hac : a ≠ c) (hbd : b ≠ d)
    (hac' : a.val%2=c.val%2) (hbd' : b.val%2=d.val%2) (hab : a.val%2 ≠ b.val%2) :
    ∃ sw x y : Bool,
      let l := arcList a (if sw then c else d) x
      let r := arcList (if sw then d else c) b y
      l.Disjoint r ∧ (l.length + r.length = 4 ∨ l.length + r.length = 6) := by
  obtain ⟨sw,x,y,h⟩ := crossArcs a b c d hac hbd hac' hbd' hab
  refine ⟨sw,x,y,?_⟩
  simp only [crossArcOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨List.disjoint_left.mpr h.1,h.2⟩
private def outsidePositions : Fin 6 → Fin 8 := ![1,2,3,5,6,7]

private def outsideAngles (sw : Bool) : Fin 6 → ℕ :=
  ![if sw then 3 else 1, 2, if sw then 1 else 3, 1, 2, 3]

private def outsideLong (sw : Bool) (inside : ℕ) : Fin 8 → Bool :=
  ![false,!sw,false,sw,false,true,decide (inside=4),false]

private theorem doubleVisitChoices (a b c d : Fin 6) (hac : a ≠ c) (hbd : b ≠ d)
    (hac' : a.val%2=c.val%2) (hbd' : b.val%2=d.val%2) (hab : a.val%2 ≠ b.val%2)
    (u v : Bool → Fin 8 → Fin 6)
    (central : ∀ sw, u sw 0 = a ∧ v sw 0 = (if sw then c else d) ∧
      u sw 4 = (if sw then d else c) ∧ v sw 4 = b)
    (angles : ∀ sw i, aperture (u sw (outsidePositions i)) (v sw (outsidePositions i)) =
      outsideAngles sw i) :
    ∃ (sw : Bool) (w : Fin 8 → Bool),
      (arcList (u sw 0) (v sw 0) (w 0)).Disjoint (arcList (u sw 4) (v sw 4) (w 4)) ∧
      (∑ i, ((if w i then (u sw i - v sw i).val else (v sw i - u sw i).val) + 1)) = 32 := by
  obtain ⟨sw,x,y,hh,sz⟩ := crossArcsSpec a b c d hac hbd hac' hbd' hab
  obtain ⟨e0,e1,e2,e3⟩ := central sw
  rw [←e0,←e1,←e2,←e3] at hh sz
  let inside := (arcList (u sw 0) (v sw 0) x).length + (arcList (u sw 4) (v sw 4) y).length
  let w (i : Fin 8) := if i=0 then x else if i=4 then y
    else turnRev (u sw i) (v sw i) (outsideLong sw inside i)
  refine ⟨sw,w,by simpa [w] using hh,?_⟩
  let len (i : Fin 8) := (if w i then (u sw i-v sw i).val else (v sw i-u sw i).val) + 1
  change (∑ i, len i) = 32
  have heq : (∑ i : Fin 8, len i) = len 0 + len 4 + ∑ i, len (outsidePositions i) := by
    simp [Fin.sum_univ_succ, outsidePositions]
    omega
  have hcentral : len 0 + len 4 = inside := by
    simp [len, w, inside, (arcSpec _ _ _).2.2.2.2]
  rw [heq,hcentral]
  have hout (i : Fin 6) :
      len (outsidePositions i) =
        if outsideLong sw inside (outsidePositions i) then 7 - outsideAngles sw i
        else 1 + outsideAngles sw i := by
    have avoid := (by decide : ∀ i : Fin 6, outsidePositions i ≠ 0 ∧ outsidePositions i ≠ 4) i
    have pos := (by decide : ∀ z i, 0 < outsideAngles z i) sw i
    have ne : u sw (outsidePositions i) ≠ v sw (outsidePositions i) := by
      intro h
      have h' := angles sw i
      rw [h] at h'
      simp [aperture] at h'
      omega
    simpa [len, w, avoid, angles] using
      costAtTurn (u sw (outsidePositions i)) (v sw (outsidePositions i)) ne
        (outsideLong sw inside (outsidePositions i))
  simp only [hout]
  have fin (i : Fin 6) : outsideLong sw inside (outsidePositions i) =
      ![!sw,false,sw,true,decide (inside=4),false] i := by fin_cases i <;> rfl
  simp only [fin]
  exact outerTurnCost sw inside sz
private theorem evenTheta (a b : Fin 3 → Fin 6)
    (ha : Function.Injective a) (hb : Function.Injective b) (q : Fin 3 → ℕ) :
    let turns (i j : Fin 3) := q i + q j + isTwoTurn (a i) (a j) + isTwoTurn (b i) (b j)
    turns 0 1 % 2 = 0 ∨ turns 1 2 % 2 = 0 ∨ turns 2 0 % 2 = 0 := by
  have h₁ := oddTriple (a 0) (a 1) (a 2) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  have h₂ := oddTriple (b 0) (b 1) (b 2) (hb.ne (by decide)) (hb.ne (by decide)) (hb.ne (by decide))
  dsimp only
  omega
private theorem joinNe {B : Type} {P : PortGraph B} {x y : B} (h : P.join x y) : x ≠ y := by
  obtain ⟨i,rfl⟩ := h
  exact (P.newBlock x i).symm

private theorem squareOfThreePaths {B : Type} (P : PortGraph B) (h : ThreePaths P) :
    ∃ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card ∧ (turnClass R.u R.v 2).card % 2=0 := by
  obtain ⟨t,u,htu,n,h⟩ := h
  let a (i : Fin 3) := P.dir t (n i)
  let b (i : Fin 3) := P.dir u (n i)
  let q (i : Fin 3) := isTwoTurn (P.dir (n i) t) (P.dir (n i) u)
  have aSucc (i : Fin 3) : a i ≠ a (i+1) := by
    intro e
    have ht : aperture (a i) (a (i+1))=2 := (h i).2.2
    simp [e,aperture] at ht
  have ai : Function.Injective a := by
    intro i j he
    have h0 := aSucc 0
    have h1 := aSucc 1
    have h2 := aSucc 2
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h0 he).elim | exact (h0 he.symm).elim | exact (h1 he).elim | exact (h1 he.symm).elim | exact (h2 he).elim | exact (h2 he.symm).elim
  have ni : Function.Injective n := fun i j e ↦ ai (congrArg (P.dir t) e)
  have bi : Function.Injective b := by
    intro i j he
    exact ni ((P.dest_dir (joinFlip (h i).2.1)).symm.trans
      ((congrArg (P.dest u) he).trans (P.dest_dir (joinFlip (h j).2.1))))
  have ev := evenTheta a b ai bi q
  have find : ∃ i : Fin 3,
      (q i + q (i+1) + isTwoTurn (a i) (a (i+1)) + isTwoTurn (b i) (b (i+1)))%2=0 := by
    rcases ev with he | he | he
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  obtain ⟨i,he⟩ := find
  let j := i+1
  let vs : Fin 4 → B := ![t,n i,u,n j]
  have nij : n i ≠ n j := by
    apply ni.ne
    exact (by decide : ∀ i : Fin 3, i ≠ i+1) i
  have niT := joinNe (h i).1
  have njT := joinNe (h j).1
  have niU := joinNe (h i).2.1
  have njU := joinNe (h j).2.1
  have vi : Function.Injective vs := by
    apply List.nodup_ofFn.mp
    change [t,n i,u,n j].Nodup
    simp [htu,niT,njT,niU,njU.symm,nij]
  have links (k : Fin 4) : P.join (vs k) (vs (k+1)) := by
    fin_cases k <;> first | exact (h i).1 | exact (h i).2.1 | exact joinFlip (h j).2.1 | exact joinFlip (h j).1
  obtain ⟨R,_,dists⟩ := orderedRing P vs vi links
  refine ⟨R,?_⟩
  have eq : (turnClass R.u R.v 2).card =
      q i + q j + isTwoTurn (a i) (a j) + isTwoTurn (b i) (b j) := by
    unfold turnClass
    conv_lhs =>
      rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole]
    simp only [dists, Fin.sum_univ_succ, Fin.isValue, Fin.default_eq_zero, Matrix.cons_val_zero,
      Fin.val_zero, Fin.succ_zero_eq_one]
    change ((if P.turn (n j) t (n i)=2 then 1 else 0) +
      ((if P.turn t (n i) u=2 then 1 else 0) + ((if P.turn (n i) u (n j)=2 then 1 else 0) +
       ((if P.turn u (n j) t=2 then 1 else 0) + 0)))) = _
    rw [SpokeFace.flipTurn P (n j) t (n i), SpokeFace.flipTurn P u (n j) t]
    simp only [q,a,b,isTwoTurn,PortGraph.turn,add_zero]
    ac_rfl
  have htip : isTwoTurn (a i) (a j)=1 := by
    unfold isTwoTurn
    rw [show aperture (a i) (a j) = 2 from (h i).2.2]
    rfl
  rw [eq]
  exact ⟨by omega,he⟩

private lemma farAndNear {B : Type} {P : PortGraph B} {n r z s : B}
    (hn : P.turn n r z = 1) (hs : P.turn z r s = 3) : P.turn n r s = 2 :=
  (by decide : ∀ a b c : Fin 6, aperture a b = 1 → aperture b c = 3 → aperture a c = 2) _ _ _ hn hs

private lemma dirDiff {B : Type} {P : PortGraph B} {t x y : B}
    (hx : P.join t x) (hy : P.join t y) (ne : x ≠ y) : P.dir t x ≠ P.dir t y :=
  fun eq ↦ ne ((P.dest_dir hx).symm.trans ((congrArg (P.dest t) eq).trans (P.dest_dir hy)))

private def twoLoopPermutation (sw : Bool) : Fin 8 → Fin 7 :=
  ![0, if sw then 4 else 6, 5, if sw then 6 else 4, 0, 3, 2, 1]

set_option maxHeartbeats 1300000 in
private lemma doubledRoot {B V : Type} {P : PortGraph B} {G : SimpleGraph V}
    (emb : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, emb x i ≠ emb y j)
    (spoke : ∀ x i, G.Adj (emb x i) (emb (P.dest x i) (P.port x i)))
    {t z : B} {n r s : Fin 3 → B} (H : SpokeHub P t z n r) (K : SpokeHub P z t r s)
    (apart : ∀ i j, n i ≠ s j) : cycleGraph 32 ⊑ G := by
  let vlist := [t,n 0,r 0,s 0,n 1,r 1,s 1]
  have uniq : vlist.Nodup := by
    have u := H.core
    have v := K.core
    dsimp only [vlist]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at u v ⊢
    grind
  let v (i : Fin 7) : B := vlist.get i
  let x (sw : Bool) (i : Fin 8) := v (twoLoopPermutation sw i)
  let u (sw : Bool) (i : Fin 8) := P.dir (x sw i) (x sw (i-1))
  let w (sw : Bool) (i : Fin 8) := P.dir (x sw i) (x sw (i+1))
  have fresh (sw : Bool) {i j : Fin 8} (ne : i ≠ j) (eq : x sw i = x sw j) :
      i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0 :=
    (by decide : ∀ sw i j, i ≠ j → twoLoopPermutation sw i = twoLoopPermutation sw j →
      i = 0 ∧ j = 4 ∨ i = 4 ∧ j = 0) _ _ _ ne (uniq.injective_get eq)
  have edges (sw : Bool) (i : Fin 8) : P.join (x sw i) (x sw (i+1)) := by
    cases sw <;> fin_cases i <;> first
      | exact H.edge1 _ | exact H.edge2 _ | exact K.edge2 _ | exact K.edge3 _
      | exact joinFlip (H.edge1 _) | exact joinFlip (H.edge2 _)
      | exact joinFlip (K.edge2 _) | exact joinFlip (K.edge3 _)
  have middle (i : Fin 3) := farAndNear (H.secondAngle i) (K.firstAngle i)
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have outer (sw : Bool) (i : Fin 6) : aperture (u sw (outsidePositions i)) (w sw (outsidePositions i))
      = outsideAngles sw i := by
    change P.turn _ _ _ = _
    cases sw <;> fin_cases i <;> first
      | exact H.firstAngle _ | exact K.secondAngle _ | exact middle _
      | exact (flip _ _ _).trans (H.firstAngle _) | exact (flip _ _ _).trans (K.secondAngle _)
      | exact (flip _ _ _).trans (middle _)
  let a := P.dir t (n 0)
  let b := P.dir t (s 0)
  let c := P.dir t (n 1)
  let d := P.dir t (s 1)
  have n01 : aperture a c = 2 := H.rootAngle 0
  have s01 : aperture b d = 2 := K.endAngle 0
  have par : ∀ a b : Fin 6, aperture a b = 2 → a ≠ b ∧ a.val%2=b.val%2 := by decide
  have nsp (i : Fin 3) : b ≠ P.dir t (n i) :=
    dirDiff (joinFlip (K.edge3 0)) (H.edge1 i) (apart i 0).symm
  have opp : a.val%2 ≠ b.val%2 :=
    (by decide : ∀ a c e b : Fin 6, aperture a c = 2 → aperture c e = 2 → aperture e a = 2 →
      b ≠ a → b ≠ c → b ≠ e → a.val%2 ≠ b.val%2) _ _ _ _
      n01 (H.rootAngle 1) (H.rootAngle 2) (nsp 0) (nsp 1) (nsp 2)
  obtain ⟨sw, choice, cross, total⟩ := doubleVisitChoices a b c d (par _ _ n01).1 (par _ _ s01).1
    (par _ _ n01).2 (par _ _ s01).2 opp u w (fun sw ↦ by cases sw <;> exact ⟨rfl,rfl,rfl,rfl⟩) outer
  apply portLiftDisjoint P emb disj spoke (x sw) (u sw) (w sw) choice _ _ _ 32 (by decide) total
  · intro i j ne eq
    rcases fresh sw ne eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cross
    · exact cross.symm
  · exact fun i ↦ P.dest_dir (edges sw i)
  · intro i
    simpa only [u,w,add_sub_cancel_right] using P.port_dir (edges sw i)

private lemma orbitHits {B : Type} {n s : Fin 3 → B} (g : B → B)
    (gn : ∀ i, g (n i) = n (i+1)) (gs : ∀ i, g (s i) = s (i+1))
    {i j : Fin 3} (h : n i = s j) (k : Fin 3) : ∃ l, n k = s l := by
  have h1 := congrArg g h
  rw [gn, gs] at h1
  have h2 := congrArg g h1
  rw [gn, gs] at h2
  rcases (by decide : ∀ a k : Fin 3, k=a ∨ k=a+1 ∨ k=a+1+1) i k with e | e | e <;> subst k
  · exact ⟨_,h⟩
  · exact ⟨_,h1⟩
  · exact ⟨_,h2⟩

private lemma movingTriple {B : Type} {f : B → B} {y : B} {n : Fin 3 → B}
    (fy : f y = y) (fn : ∀ i, f (n i) = n (i+1)) {i : Fin 3} (ne : n i ≠ n (i+1)) :
    y ≠ n i := by
  intro e
  have h := congrArg f e
  rw [fy, fn, e] at h
  exact ne h

set_option maxHeartbeats 1000000 in
private lemma distinctHubEnds {B : Type} {P : PortGraph B} {t z y : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z y r s)
    (g : PortMotion P) (gt : g.f t=t) (gy : g.f y=y)
    (gn : ∀ i, g.f (n i)=n (i+1)) (gs : ∀ i, g.f (s i)=s (i+1))
    (nt : t ≠ y) (apart : ∀ i j, n i ≠ s j)
    (no8 : ∀ R : PortRing P 8, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False) : False := by
  let list := [t,n 0,r 0,s 0,y,s 1,r 1,n 1]
  have distinct : list.Nodup := by
    have h := H.core
    have k := K.core
    dsimp only [list]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at h k ⊢
    have hn0 := movingTriple gy gn (i:=0) (by change n 0 ≠ n 1; tauto)
    have hn1 := movingTriple gy gn (i:=1) (by change n 1 ≠ n 2; tauto)
    have hs0 := movingTriple gt gs (i:=0) (by change s 0 ≠ s 1; tauto)
    have hs1 := movingTriple gt gs (i:=1) (by change s 1 ≠ s 2; tauto)
    grind
  let x (i : Fin 8) := list.get i
  have edges (i : Fin 8) : P.join (x i) (x (i+1)) := by
    fin_cases i <;> first | exact H.edge1 _ | exact H.edge2 _ | exact K.edge2 _ | exact K.edge3 _
                          | exact joinFlip (H.edge1 _) | exact joinFlip (H.edge2 _)
                          | exact joinFlip (K.edge2 _) | exact joinFlip (K.edge3 _)
  obtain ⟨R, _, coeff⟩ := orderedRing P x distinct.injective_get edges
  have mid (i : Fin 3) := farAndNear (H.secondAngle i) (K.firstAngle i)
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have angles (i : Fin 8) : aperture (R.u i) (R.v i) = (![2,3,2,1,2,1,2,3] : Fin 8 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact (flip _ _ _).trans (H.rootAngle 0)
    · exact H.firstAngle 0
    · exact mid 0
    · exact K.secondAngle 0
    · exact K.endAngle 0
    · exact (flip _ _ _).trans (K.secondAngle 1)
    · exact (flip _ _ _).trans (mid 1)
    · exact (flip _ _ _).trans (H.firstAngle 1)
  have ct : (turnClass R.u R.v 2).card = 4 := by
    simp only [turnClass, angles]
    decide
  exact no8 R (by omega) (by omega)

private lemma shortHubCollision {B : Type} {P : PortGraph B} {t z : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z t r s)
    {j : Fin 3} (eq : s 0 = n j)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False) : False := by
  have mid := farAndNear (H.secondAngle 0) (K.firstAngle 0)
  have n0 : n 0 ≠ s 0 := by
    intro e
    rw [e] at mid
    simp [PortGraph.turn, aperture] at mid
  have jnz : j ≠ 0 := by rintro rfl; exact n0 eq.symm
  have flip (a b c : B) : P.turn a b c = P.turn c b a := min_comm _ _
  have atT : P.turn (s 0) t (n 0) = 2 := by
    rw [eq]
    fin_cases j
    · contradiction
    · exact (flip _ _ _).trans (H.rootAngle 0)
    · exact H.rootAngle 2
  let list := [t,n 0,r 0,s 0]
  have nodup : list.Nodup := by
    have h := H.core
    have k := K.core
    dsimp only [list]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at h k ⊢
    grind
  let x (i : Fin 4) := list.get i
  have edges (i : Fin 4) : P.join (x i) (x (i+1)) := by
    fin_cases i
    · exact H.edge1 0
    · exact H.edge2 0
    · exact K.edge2 0
    · exact K.edge3 0
  obtain ⟨R, _, coeff⟩ := orderedRing P x nodup.injective_get edges
  have angles (i : Fin 4) : aperture (R.u i) (R.v i) = (![2,3,2,1] : Fin 4 → ℕ) i := by
    rw [coeff]
    fin_cases i
    · exact atT
    · exact H.firstAngle 0
    · exact mid
    · exact K.secondAngle 0
  have ct : (turnClass R.u R.v 2).card = 2 := by
    simp only [turnClass,angles]
    decide
  exact no4 R (by omega) (by omega)

private lemma twoHubsElim {B V : Type} {P : PortGraph B} {G : SimpleGraph V}
    (emb : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, emb x i ≠ emb y j)
    (spoke : ∀ x i, G.Adj (emb x i) (emb (P.dest x i) (P.port x i)))
    (no32 : ¬ cycleGraph 32 ⊑ G)
    (no3p : ¬ ThreePaths P)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    (no8 : ∀ R : PortRing P 8, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card % 2 = 0 → False)
    {t z y : B} {n r s : Fin 3 → B}
    (H : SpokeHub P t z n r) (K : SpokeHub P z y r s) (g : PortMotion P)
    (gt : g.f t=t) (gy : g.f y=y) (gn : ∀ i, g.f (n i)=n (i+1))
    (gs : ∀ i, g.f (s i)=s (i+1)) : False := by
  classical
  by_cases ne : ∀ i j, n i ≠ s j
  · by_cases eq : y=t
    · subst y
      exact no32 (doubledRoot emb disj spoke H K ne)
    · exact distinctHubEnds H K g gt gy gn gs (Ne.symm eq) ne no8
  · push Not at ne
    obtain ⟨i,j,ij⟩ := ne
    by_cases eq : y=t
    · subst y
      obtain ⟨k,hk⟩ := orbitHits g.f gs gn ij.symm 0
      exact shortHubCollision H K hk no4
    · apply no3p
      refine ⟨t,y,Ne.symm eq,n,fun k ↦ ⟨H.edge1 k,?_,H.rootAngle k⟩⟩
      obtain ⟨l,hl⟩ := orbitHits g.f gn gs ij k
      rw [hl]
      exact K.edge3 l

private theorem squareOfTwoTriangle {B : Type} (P : PortGraph B)
    (rotate : ∀ {t a b : B}, P.join t a → P.join t b → P.turn a t b=2 →
      ∃ g : PortMotion P, g.f t=t ∧ g.f a=b ∧ g.f (g.f (g.f a))=a)
    {t a b : B} (ta : P.join t a) (tb : P.join t b) (ab : P.join a b)
    (two : P.turn a t b=2) :
    ∃ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card ∧ (turnClass R.u R.v 2).card % 2=0 := by
  obtain ⟨g,fix,step,revolve⟩ := rotate ta tb two
  let c := g.f b
  have back : g.f c = a := by
    change g.f (g.f b) = a
    rwa [step] at revolve
  have tc : P.join t c := by simpa only [fix] using g.join tb
  have bc : P.join b c := by simpa only [step] using g.join ab
  have ca : P.join c a := by simpa only [back] using g.join bc
  have angle1 : P.turn b t c = 2 := by
    have h := g.turn ta tb
    rw [fix,step,two] at h
    exact h
  have angle2 : P.turn c t a = 2 := by
    have h := g.turn tb tc
    rw [fix,back,angle1] at h
    exact h
  let vs : Fin 4 → B := ![t,a,b,c]
  have simple : Function.Injective vs := by
    apply List.nodup_ofFn.mp
    change [t,a,b,c].Nodup
    simp [joinNe ta,joinNe tb,joinNe tc,joinNe ab,(joinNe ca).symm,joinNe bc]
  have links (i : Fin 4) : P.join (vs i) (vs (i+1)) := by
    fin_cases i <;> first | exact ta | exact ab | exact bc | exact joinFlip tc
  obtain ⟨R,_,dists⟩ := orderedRing P vs simple links
  let pa := P.dir b a
  let pt := P.dir b t
  let pc := P.dir b c
  have vone : P.turn t a b = P.turn t b c := by
    have h := g.turn (joinFlip ta) ab
    rw [fix,step] at h
    exact h.symm
  have vthree : P.turn b c t = P.turn a b t := by
    have h := g.turn (joinFlip ab) (joinFlip tb)
    rwa [fix,step] at h
  have edge_eq : ∀ {x y : B}, P.join b x → P.join b y → P.dir b x=P.dir b y → x=y := by
    intro x y hx hy eq
    exact (P.dest_dir hx).symm.trans ((congrArg (P.dest b) eq).trans (P.dest_dir hy))
  have weights := oddTriple pa pc pt
    (fun e ↦ (joinNe ca).symm (edge_eq (joinFlip ab) bc e))
    (fun e ↦ (joinNe tc).symm (edge_eq bc (joinFlip tb) e))
    (fun e ↦ joinNe ta (edge_eq (joinFlip tb) (joinFlip ab) e))
  have eq : (turnClass R.u R.v 2).card =
      1 + (isTwoTurn pa pc + isTwoTurn pc pt + isTwoTurn pt pa) := by
    unfold turnClass
    conv_lhs => rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole]
    simp only [dists, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one]
    change ((if P.turn c t a=2 then 1 else 0) +
      ((if P.turn t a b=2 then 1 else 0) + ((if P.turn a b c=2 then 1 else 0) +
       ((if P.turn b c t=2 then 1 else 0) + 0)))) = _
    rw [angle2,vone,vthree,SpokeFace.flipTurn P t b c,SpokeFace.flipTurn P a b t]
    simp only [if_true,add_zero,pa,pt,pc,isTwoTurn,PortGraph.turn]
    ac_rfl
  exact ⟨R,by omega,by omega⟩

private theorem uniformTriangleExcluded {B : Type} (P : PortGraph B)
    (rot : ∀ s : B, ∃ M : PortMotion P, M.f s=s ∧
      (∀ i, M.f (P.dest s i)=P.dest s (i+2)) ∧ ∀ y, M.f (M.f (M.f y))=y)
    (no111 : ∀ R : PortRing P 3, (∀ i, aperture (R.u i) (R.v i)=1) → False)
    (no4 : ∀ R : PortRing P 4, 1 ≤ (turnClass R.u R.v 2).card →
      (turnClass R.u R.v 2).card%2=0 → False) : ¬ UniformTri P := by
  rintro ⟨r,d,hd,h⟩
  rcases hd with rfl | rfl
  · have h0 := joinNe (h 0).1
    have h1 := joinNe (h 1).1
    have h2 := joinNe (h 2).1
    have inj : Function.Injective r := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h0 e).elim | exact (h0 e.symm).elim | exact (h1 e).elim | exact (h1 e.symm).elim | exact (h2 e).elim | exact (h2 e.symm).elim
    obtain ⟨R,_,angs⟩ := orderedRing P r inj (fun i ↦ (h i).1)
    apply no111 R
    intro i
    rw [angs,SpokeFace.flipTurn,show i-1=i+2 from (by decide : ∀ i : Fin 3, i-1=i+2) i]
    exact (h i).2
  · have point {t a b : B} (ta : P.join t a) (tb : P.join t b) (turn : P.turn a t b=2) :
        ∃ M : PortMotion P, M.f t=t ∧ M.f a=b ∧ M.f (M.f (M.f a))=a := by
      obtain ⟨M,h₁,h₂,h₃⟩ := pointRotation P rot ta tb turn
      exact ⟨M,h₁,h₂,h₃ a⟩
    obtain ⟨R,hp,he⟩ := squareOfTwoTriangle P (fun ha hb ht ↦ point ha hb ht)
      (h 0).1 (joinFlip (h 2).1) (h 1).1 (h 0).2
    exact no4 R hp he

private lemma fanExceptional {l s A H : ℕ}
    (a₁ : 1 ≤ A) (a₃ : A ≤ 3) (h₁ : 1 ≤ H) (h₃ : H ≤ 3)
    (even : fanCount 2 s l A H 2 % 2 = 0)
    (absent : ¬ anglePower (fanCount 1 s l A H 2) (fanCount 2 s l A H 2)
      (fanCount 3 s l A H 2)) :
    (l=0 ∧ ((A=2 ∧ H=3) ∨ (A=3 ∧ H=2))) ∨ (l=3 ∧ A=3 ∧ H=3) := by
  let p := runCount 1 (s+1) l
  let q := runCount 2 (s+1) l
  let e (d : ℕ) := marks d A + marks d H + marks d 2
  have prop : p+q=l ∧ p ≤ 2*q+2 ∧ 2*q ≤ p+2 := by
    dsimp only [p,q]
    rw [runCount_one,runCount_two]
    omega
  have three : e 1 + e 2 + e 3 = 3 ∧ 1 ≤ e 2 := by
    dsimp only [e]
    interval_cases A <;> interval_cases H <;> decide
  have fa (d) : fanCount d s l A H 2 = runCount d (s+1) l + e d := by
    simp [e,fanCount,Nat.add_assoc]
  rw [fa,fa,fa,runCount_three,zero_add] at absent
  rw [fa] at even
  have res := anglePower_of_periodic_path prop.2.1 prop.2.2 (Or.inr three) (by omega) even
  rcases res with pow | case₁ | case₂ | case₃
  · exact (absent pow).elim
  · omega
  · left
    refine ⟨by omega,?_⟩
    obtain ⟨_,_,e1,e2,e3⟩ := case₂
    dsimp only [e,marks] at e1 e2 e3
    interval_cases A <;> interval_cases H <;> norm_num at *
  · right
    refine ⟨by omega,?_⟩
    obtain ⟨_,_,e1,e2,e3⟩ := case₃
    dsimp only [e,marks] at e1 e2 e3
    interval_cases A <;> interval_cases H <;> norm_num at *

private lemma PortRing.link {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n] (R : PortRing P n)
    (i : Fin n) : P.join (R.pos i) (R.pos (i+1)) := ⟨_,R.ahead i⟩

private lemma PortRing.turn_eq {B : Type} {P : PortGraph B} {n : ℕ} [NeZero n] (R : PortRing P n)
    (i : Fin n) : P.turn (R.pos (i-1)) (R.pos i) (R.pos (i+1)) = aperture (R.u i) (R.v i) := by
  have next (j : Fin n) : P.dir (R.pos j) (R.pos (j+1)) = R.v j := by
    conv_lhs => arg 3; rw [← R.ahead j]
    exact P.dir_dest _ _
  have prev := P.port_dir (R.link (i-1))
  rw [next,R.back,sub_add_cancel] at prev
  rw [PortGraph.turn,← prev,next]

private theorem getSpokeFace {B : Type} {P : PortGraph B} {m : ℕ} (t : PortTrail P m)
    (E : BackEdges t)
    (bad : ∀ {n} [NeZero n] (D : PortRing P n), 3 ≤ n →
      ¬ anglePower (turnClass D.u D.v 1).card (turnClass D.u D.v 2).card (turnClass D.u D.v 3).card)
    (no111 : ∀ D : PortRing P 3, (∀ i, aperture (D.u i) (D.v i) = 1) → False)
    (noT : ∀ {a b c : B}, P.join a b → P.join b c → P.join c a →
      P.turn a b c = 3 → P.turn b c a = 2 → P.turn c a b = 2 → False) :
    ∃ t a b z d c, SpokeFace P t a b z d c := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, E.j = E.i+l+1 := ⟨E.j-E.i-1, by have := E.lt; omega⟩
  have small : E.i+l+1 < m := by have := E.inner; omega
  let R := intervalRing t E.i l E.a E.b small E.closeA.symm (E.closeB.symm.trans (congrArg t.point hl))
  let A := aperture (P.port (t.point m) E.a) (t.leave E.i)
  let H := aperture (P.port (t.point (E.i+l)) (t.leave (E.i+l))) (P.port (t.point m) E.b)
  have width : ∀ i, aperture (R.u i) (R.v i) = fanAngles E.i l A H 2 i := by
    have w := intervalAngles t E.i l E.a E.b small E.closeA.symm (E.closeB.symm.trans (congrArg t.point hl))
    have e : aperture E.b E.a = 2 := (min_comm _ _).trans E.tip
    simpa only [e] using w
  have crit (i : Fin (l+3)) : 1 ≤ fanAngles E.i l A H 2 i ∧ fanAngles E.i l A H 2 i ≤ 3 := by
    rw [← width]
    exact (by decide : ∀ x y : Fin 6, x ≠ y → 1 ≤ aperture x y ∧ aperture x y ≤ 3) _ _
      (R.different (by omega) i)
  have aa : 1 ≤ A ∧ A ≤ 3 := by simpa [fanAngles] using crit 0
  have hh : 1 ≤ H ∧ H ≤ 3 := by simpa [fanAngles] using crit ⟨l+1, by omega⟩
  have absent := bad R (by omega)
  rw [ringCount R width,ringCount R width,ringCount R width] at absent
  have ex := fanExceptional aa.1 aa.2 hh.1 hh.2 (doubleBackEven t E l hl bad no111) absent
  have w (i) := (R.turn_eq i).trans (width i)
  rcases ex with ⟨rfl,u⟩ | ⟨rfl,hA,hH⟩
  · rcases u with ⟨e,f⟩ | ⟨e,f⟩
    · exact (noT (R.link 0) (R.link 1) (R.link 2)
        ((w 1).trans f)
        (w 2)
        ((w 0).trans e)).elim
    · exact (noT (R.link 2) (R.link 0) (R.link 1)
        ((w 0).trans e)
        ((w 1).trans f)
        (w 2)).elim
  · refine ⟨R.pos 5,R.pos 0,R.pos 1,R.pos 2,R.pos 3,R.pos 4, ?_,R.link 5,R.link 0,
      R.link 1,R.link 2,R.link 3,R.link 4,?_,?_,?_,?_⟩
    · exact (show ([5,0,1,2,3,4] : List (Fin 6)).Nodup by decide).map R.injective
    · exact (turnFlip P _ _ _).trans (show P.turn (R.pos 4) (R.pos 5) (R.pos 0)=2 from w 5)
    · exact (w 0).trans hA
    · exact (turnFlip P _ _ _).trans ((w 4).trans hH)
    · have e1 : P.turn (R.pos 0) (R.pos 1) (R.pos 2) = stepWidth (E.i+1) := w 1
      have e2 : P.turn (R.pos 1) (R.pos 2) (R.pos 3) = stepWidth (E.i+2) := w 2
      have e3 : P.turn (R.pos 2) (R.pos 3) (R.pos 4) = stepWidth (E.i+3) := w 3
      dsimp only
      rw [e1,e2,e3]
      unfold stepWidth
      split <;> split <;> split <;> omega

private lemma noUnitTriangle {B V : Type} {G : SimpleGraph V} (P : PortGraph B)
    (c : B → (cycleGraph 6).Copy G) (disj : ∀ {x y : B}, x ≠ y → ∀ i j, c x i ≠ c y j)
    (spoke : ∀ x i, G.Adj (c x i) (c (P.dest x i) (P.port x i)))
    (uniq : ∀ f g : (cycleGraph 6).Copy G,
      (∃ i j, f i = g j) → Set.range f = Set.range g)
    (R : PortRing P 3) (unit : ∀ i, aperture (R.u i) (R.v i) = 1) : False := by
  let a (i : Fin 3) := c (R.pos i) (R.u i)
  let b (i : Fin 3) := c (R.pos i) (R.v i)
  have ab (i) : G.Adj (a i) (b i) :=
    (c (R.pos i)).toHom.map_adj ((by decide :
      ∀ x y : Fin 6, aperture x y = 1 → (cycleGraph 6).Adj x y) _ _ (unit i))
  have ba (i) : G.Adj (b i) (a (i+1)) := by
    simpa only [a,b,R.ahead,R.back] using spoke (R.pos i) (R.v i)
  let owner (i : Fin 6) : Fin 3 := ⟨i.val/2, by omega⟩
  let pin (i : Fin 6) := if i.val%2=0 then R.u (owner i) else R.v (owner i)
  let f (i : Fin 6) := c (R.pos (owner i)) (pin i)
  have inj : Function.Injective f := by
    intro i j e
    by_cases h : owner i = owner j
    · have eq : pin i = pin j := by
        dsimp only [f] at e
        rw [h] at e
        exact (c _).injective e
      dsimp only [pin] at eq
      rw [h] at eq
      have ne := R.different (by decide) (owner j)
      have hv : i.val/2=j.val/2 := congrArg Fin.val h
      apply Fin.ext
      split at eq <;> split at eq <;> first | omega | exact (ne eq).elim | exact (ne eq.symm).elim
    · exact (disj (R.injective.ne h) _ _ e).elim
  have consec (i : Fin 6) : G.Adj (f i) (f (i+1)) := by
    fin_cases i <;> first | exact ab 0 | exact ba 0 | exact ab 1 | exact ba 1 | exact ab 2 | exact ba 2
  let d : (cycleGraph 6).Copy G := ⟨⟨f, by
      intro i j h
      have h' := (by decide : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
        j=i+1 ∨ i=j+1) i j h
      rcases h' with rfl | rfl
      · exact consec _
      · exact (consec _).symm⟩, inj⟩
  have he := uniq d (c (R.pos 0)) ⟨0,R.u 0,rfl⟩
  have mem : a 1 ∈ Set.range (c (R.pos 0)) := he ▸ (show a 1 ∈ Set.range d from ⟨2,rfl⟩)
  obtain ⟨j, eq⟩ := mem
  exact disj (R.injective.ne (by decide : (0 : Fin 3) ≠ 1)) _ _ eq

private lemma distinctBlocks {V : Type} {G : SimpleGraph V}
    (h : ∀ c d : (cycleGraph 6).Copy G, (∃ i j, c i = d j) → Set.range c = Set.range d)
    {c d : (cycleGraph 6).Copy G} (hne : Set.range c ≠ Set.range d) :
    ∀ i j, c i ≠ d j := fun i j he ↦ hne (h c d ⟨i,j,he⟩)

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ hc hb hd ht hn h3 hpair h4 h5 h6 h8 h16 hcover huniq hcollar hlink
    hdiv hlo hpow hprime hinv
  classical
  let B := {S : Set V // ∃ c : (cycleGraph 6).Copy G, Set.range c = S}
  let c (s : B) : (cycleGraph 6).Copy G := s.property.choose
  have cr (s : B) : Set.range (c s) = s.val := s.property.choose_spec
  let around (v : V) := (hcover v).choose
  let owner (v : V) : B := ⟨Set.range (around v), around v, rfl⟩
  have belongs (v : V) : v ∈ (owner v).val := ⟨0, (hcover v).choose_spec⟩
  have same {s : B} {v : V} (hv : v ∈ s.val) : owner v = s := by
    apply Subtype.ext
    rw [← cr s] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact huniq (around v) (c s) ⟨0, i, (hcover v).choose_spec.trans hi.symm⟩
  have inC (v : V) : ∃ i, c (owner v) i = v := by
    change v ∈ Set.range (c (owner v))
    rw [cr]
    exact belongs v
  let idx (v : V) := (inC v).choose
  have ci (v : V) : c (owner v) (idx v) = v := (inC v).choose_spec
  let w (s : B) := (hcollar (c s)).choose
  have hW (s : B) := (hcollar (c s)).choose_spec
  have od (s : B) (i : Fin 6) : owner (w s i) ≠ s := by
    intro h
    have e := ci (w s i)
    rw [h] at e
    exact (hW s).1 _ i e
  have ad (s : B) (i : Fin 6) : G.Adj (c s i) (c (owner (w s i)) (idx (w s i))) := by
    rw [ci]
    exact (hW s).2.1 i
  have neq {s t : B} (h : s ≠ t) : Set.range (c s) ≠ Set.range (c t) := by
    rw [cr, cr]
    exact fun e ↦ h (Subtype.ext e)
  have oi (s : B) (i : Fin 6) : owner (c s i) = s := by
    apply same
    rw [← cr]
    exact ⟨i,rfl⟩
  have wi (s : B) (i : Fin 6) : w (owner (w s i)) (idx (w s i)) = c s i := by
    let t := owner (w s i)
    have hthird (u : B) (j : Fin 6) (v : V) (hv : G.Adj (c u j) v) :
        v = c u (j+1) ∨ v = c u (j+5) ∨ v = w u j := by
      have plus : ∀ k : Fin 6, (cycleGraph 6).Adj k (k+1) ∧ (cycleGraph 6).Adj k (k+5) := by decide
      have diff : ∀ k : Fin 6, k+1 ≠ k+5 := by decide
      exact cubic_three_nbrs hd ((c u).toHom.map_adj (plus j).1)
        ((c u).toHom.map_adj (plus j).2) ((hW u).2.1 j) ((c u).injective.ne (diff j))
        ((hW u).1 _ j) ((hW u).1 _ j) v hv
    have hy := hthird t (idx (w s i)) (c s i) (ad s i).symm
    rcases hy with h | h | h
    · exact False.elim ((od s i) ((oi t (idx (w s i)+1)).symm.trans ((congrArg owner h.symm).trans (oi s i))))
    · exact False.elim ((od s i) ((oi t (idx (w s i)+5)).symm.trans ((congrArg owner h.symm).trans (oi s i))))
    · exact h.symm
  let P : PortGraph B := {
    dest := fun s i ↦ owner (w s i)
    port := fun s i ↦ idx (w s i)
    newBlock := od
    separate := by
      intro s i j he
      change owner (w s i) = owner (w s j) at he
      have e := ad s j
      rw [← he] at e
      exact (hlink _ _ (neq (od s i).symm) _ _ _ _ (ad s i) e).1
    returnBlock := by
      intro s i
      rw [wi, oi]
    returnPort := by
      intro s i
      rw [wi]
      apply (c s).injective
      have hu := ci (c s i)
      rwa [oi] at hu }
  have pairwiseC : ∀ {s t : B}, s ≠ t → ∀ i j, c s i ≠ c t j :=
    fun {_ _} h ↦ distinctBlocks huniq (neq h)
  have lift := @portLift B V G P c pairwiseC ad
  let : Fintype B := Fintype.ofFinite _
  let : Nonempty B := ⟨owner (h6.some 0)⟩
  obtain ⟨m, t, ⟨junction⟩⟩ := takeBackEdges P
  have rot (s : B) := rt_rotate hc hd (fun d ↦ by
    obtain ⟨r,h₁,h₂,_⟩ := hcollar d
    exact ⟨r,h₁,h₂⟩) hcover huniq ht (c s)
  have motion (g : G ≃g G) : ∃ M : PortMotion P,
      (∀ s, M.f s = owner (g (c s 0))) ∧
      (∀ v, M.f (owner v) = owner (g v)) ∧
      (∀ s i, M.f (P.dest s i) = P.dest (M.f s) (idx (g (c s i)))) ∧
      ((∀ v, g (g (g v)) = v) → ∀ s, M.f (M.f (M.f s)) = s) := by
    let act (a : G ≃g G) (s : B) := owner (a (c s 0))
    have own (a : G ≃g G) (s : B) (i : Fin 6) : owner (a (c s i)) = act a s := by
      apply same
      rw [← cr]
      have re : Set.range (a ∘ c s) = Set.range (c (act a s)) :=
        huniq (a.toCopy.comp (c s)) (c (act a s)) ⟨0, idx (a (c s 0)), (ci _).symm⟩
      rw [← re]
      exact ⟨i, rfl⟩
    have on (a : G ≃g G) (v : V) : act a (owner v) = owner (a v) := by
      have hh := (own a (owner v) (idx v)).symm
      rwa [ci] at hh
    have inj : Function.Injective (act g) := by
      intro s t he
      have e := congrArg (act g.symm) he
      change act g.symm (owner (g (c s 0))) = act g.symm (owner (g (c t 0))) at e
      simpa only [on, g.symm_apply_apply, oi] using e
    let d (s : B) (i : Fin 6) := idx (g (c s i))
    have coord (s : B) (i : Fin 6) : c (act g s) (d s i) = g (c s i) := by
      have e := ci (g (c s i))
      rwa [own] at e
    have dest (s : B) (i : Fin 6) : act g (P.dest s i) = P.dest (act g s) (d s i) := by
      change act g (owner (w s i)) = owner (w (act g s) (d s i))
      rw [on]
      apply congrArg owner
      have ha := g.map_rel_iff.mpr ((hW s).2.1 i)
      rw [← coord s i] at ha
      have outside : owner (g (w s i)) ≠ act g s := (on g _ ▸ inj.ne (od s i))
      rcases rt_neighbors hd (c (act g s)) (w (act g s)) (hW _).1 (hW _).2.1 (d s i) ha with h | h | h
      · exact False.elim (outside ((congrArg owner h).trans (oi _ _)))
      · exact False.elim (outside ((congrArg owner h).trans (oi _ _)))
      · exact h
    have widths (s : B) (i j : Fin 6) : aperture (d s i) (d s j) = aperture i j := by
      have di : Function.Injective (d s) := by
        intro u v h
        exact (c s).injective (g.injective ((coord s u).symm.trans
          ((congrArg (c (act g s)) h).trans (coord s v))))
      have da (u : Fin 6) : (cycleGraph 6).Adj (d s u) (d s (u+1)) := by
        have e : G.Adj (g (c s u)) (g (c s (u+1))) := g.map_rel_iff.mpr ((c s).toHom.map_adj (rt_adj u))
        rw [← coord, ← coord] at e
        rcases rt_neighbors hd (c (act g s)) (w (act g s)) (hW _).1 (hW _).2.1 (d s u) e with h | h | h
        · rw [(c _).injective h]
          exact rt_adj _
        · rw [(c _).injective h]
          exact rt_prev _
        · exact False.elim ((hW _).1 _ _ h)
      rcases rt_affine (d s) di da with h | h
      · rw [h i, h j]
        exact (by decide : ∀ a k l : Fin 6, aperture (a+k) (a+l) = aperture k l) _ _ _
      · rw [h i, h j]
        exact (by decide : ∀ a k l : Fin 6, aperture (a-k) (a-l) = aperture k l) _ _ _
    let M : PortMotion P := {
      f := act g
      inj := inj
      join := by
        rintro x y ⟨i,rfl⟩
        exact ⟨d x i, (dest x i).symm⟩
      turn := by
        rintro x y z ⟨i,rfl⟩ ⟨j,rfl⟩
        simp only [PortGraph.turn, dest, P.dir_dest, widths] }
    refine ⟨M, fun _ ↦ rfl, on g, dest, ?_⟩
    intro hg s
    change act g (act g (owner (g (c s 0)))) = s
    calc
      _ = act g (owner (g (g (c s 0)))) := congrArg (act g) (on g (g (c s 0)))
      _ = owner (g (g (g (c s 0)))) := on g _
      _ = s := by rw [hg, oi]
  have coordinates (s : B) (i : Fin 6) : idx (c s i) = i := by
    apply (c s).injective
    have e := ci (c s i)
    rwa [oi] at e
  have portRotate (s : B) : ∃ M : PortMotion P, M.f s = s ∧
      (∀ i : Fin 6, M.f (P.dest s i) = P.dest s (i+2)) ∧ (∀ t, M.f (M.f (M.f t)) = t) := by
    obtain ⟨g, hg, step⟩ := rot s
    obtain ⟨M, mf, _, dest, cub⟩ := motion g
    have hs : M.f s = s := by rw [mf, step, oi]
    exact ⟨M, hs, fun i ↦ by rw [dest, hs, step, coordinates], cub hg⟩
  have portTrans (s t : B) (i j : Fin 6) : ∃ M : PortMotion P,
      M.f s = t ∧ M.f (P.dest s i) = P.dest t j := by
    obtain ⟨g, hg⟩ := ht (c s i) (c t j)
    obtain ⟨M, _, on, dest, _⟩ := motion g
    have hs := on (c s i)
    rw [oi, hg, oi] at hs
    exact ⟨M, hs, by rw [dest, hs, hg, coordinates]⟩

  have no111 := noUnitTriangle P c pairwiseC ad huniq
  have getPower := @powerOfRing B V G P c pairwiseC ad
  by_contra unavailable
  have bad {n} [NeZero n] (D : PortRing P n) (hn : 3 ≤ n) := fun h ↦ unavailable (getPower D hn h)
  have no4 (R : PortRing P 4) (hq : 1 ≤ (turnClass R.u R.v 2).card)
      (he : (turnClass R.u R.v 2).card%2=0) : False := by
    obtain ⟨ch,len⟩ := midpointTurns R.u R.v (R.different (by decide)) hq he
    exact h16 (lift R.pos R.injective R.u R.v ch R.ahead R.back 16 (by decide) (by simpa using len))
  obtain ⟨x,a,b,z,d,e,face⟩ := getSpokeFace t junction (@bad) no111
    (noPortTriangle P portTrans no4)
  have no32 : ¬ cycleGraph 32 ⊑ G := fun h ↦ unavailable ⟨5, by decide,h⟩
  have no8 (R : PortRing P 8) (hq : 1 ≤ (turnClass R.u R.v 2).card)
      (he : (turnClass R.u R.v 2).card%2=0) : False := by
    obtain ⟨ch,len⟩ := midpointTurns R.u R.v (R.different (by decide)) hq he
    exact no32 (lift R.pos R.injective R.u R.v ch R.ahead R.back 32 (by decide) (by simpa using len))
  have noPaths : ¬ ThreePaths P := by
    intro h
    obtain ⟨R, hp, he⟩ := squareOfThreePaths P h
    exact no4 R hp he
  have noOuter : ¬ ShortOuter P := by
    rintro ⟨v,l,m,j,r,hin,edges,hl,hr,hs,hj,angles⟩
    obtain ⟨R,he,coeff⟩ := orderedRing P v hin edges
    obtain ⟨pos,sum⟩ := firstOuterSpec l m j r hl hr hs hj
    obtain ⟨ch,hw⟩ := fixedTurnDirections R.u R.v _ _ (fun k ↦ (coeff k).trans (angles k)) pos 32 sum
    exact no32 (lift R.pos R.injective R.u R.v ch R.ahead R.back 32 (by decide) hw)
  have noUniform : ¬ UniformTri P := uniformTriangleExcluded P portRotate no111 no4
  obtain ⟨M,mt,ma,mp⟩ := pointRotation P portRotate face.ta (joinFlip face.ct) face.tip
  obtain ⟨mz,mb,_,hub⟩ := completeFan face M mt ma (mp a) noPaths noUniform noOuter
  obtain ⟨b',y,d',face'⟩ := transferFace P portTrans face (joinFlip (hub.edge3 0))
    (joinFlip (hub.edge3 1)) (hub.endAngle 0)
  obtain ⟨my,mb',_,hub'⟩ := completeFan face' M mz rfl (mp b) noPaths noUniform noOuter
  exact twoHubsElim c pairwiseC ad no32 noPaths no4 no8 hub hub' M mt my
    (orbitTriple_next M.f a (mp a)) (orbitTriple_next M.f b' (mp b'))
