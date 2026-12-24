import OMAReductions.R_wp_szymanski_s_conjecture_R1_H2_R1

namespace OMA.P_szymanski_n4

open OMA.S_wp_szymanski_s_conjecture

/-- Vertex of Q_n from natural number bitmask. -/
def vtx (n k : ℕ) : Fin n → Bool := fun i => k.testBit i.val

/-- Natural number index of a vertex of Q_3. -/
def idx3 (v : Fin 3 → Bool) : Fin 8 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> decide⟩

/-- Natural number index of a vertex of Q_4. -/
def idx4 (v : Fin 4 → Bool) : Fin 16 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
   (if v 2 then 4 else 0) + (if v 3 then 8 else 0), by
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide⟩

lemma vtx_idx3 (v : Fin 3 → Bool) : vtx 3 (idx3 v).val = v := by
  funext i; fin_cases i <;> simp only [vtx, idx3] <;>
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [h0, h1, h2] <;> decide

lemma idx3_vtx (k : Fin 8) : idx3 (vtx 3 k.val) = k := by
  fin_cases k <;> decide

lemma vtx_idx4 (v : Fin 4 → Bool) : vtx 4 (idx4 v).val = v := by
  funext i; fin_cases i <;> simp only [vtx, idx4] <;>
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> simp [h0, h1, h2, h3] <;> decide

lemma idx4_vtx (k : Fin 16) : idx4 (vtx 4 k.val) = k := by
  fin_cases k <;> decide

/-- A 2-1 routing request on Q_3: maps each target t ∈ Fin 8 to its source src t ∈ Fin 8,
    with each source appearing at most twice. -/
def Is21 (src : Fin 8 → Fin 8) : Prop :=
  ∀ u : Fin 8, (Finset.univ.filter (fun t : Fin 8 => src t = u)).card ≤ 2

/-- A 2-1 request on Q_3 is routable if there are pairwise dart-disjoint walks from src t to t. -/
def Routable21 (src : Fin 8 → Fin 8) : Prop :=
  ∃ P : ∀ t : Fin 8, (hypercube 3).Walk (vtx 3 (src t).val) (vtx 3 t.val),
    ∀ t₁ t₂ : Fin 8, t₁ ≠ t₂ → (P t₁).darts.Disjoint (P t₂).darts

/-- Projection from Q_4 to Q_3 dropping coordinate d. -/
def proj4 (d : Fin 4) (v : Fin 4 → Bool) : Fin 3 → Bool :=
  fun i => v (d.succAbove i)

/-- Embedding Q_3 into slice s of Q_4 at coordinate d. -/
def unproj4 (d : Fin 4) (s : Bool) (w : Fin 3 → Bool) : Fin 4 → Bool :=
  Fin.insertNth d s w

lemma proj4_unproj4 (d : Fin 4) (s : Bool) (w : Fin 3 → Bool) :
    proj4 d (unproj4 d s w) = w := by
  funext i
  simp [proj4, unproj4]

lemma unproj4_at (d : Fin 4) (s : Bool) (w : Fin 3 → Bool) :
    unproj4 d s w d = s := by
  simp [unproj4]

lemma unproj4_proj4 (d : Fin 4) (v : Fin 4 → Bool) :
    unproj4 d (v d) (proj4 d v) = v := by
  funext i
  fin_cases d <;> fin_cases i <;> rfl

lemma unproj4_adj (d : Fin 4) (s : Bool) {w₁ w₂ : Fin 3 → Bool}
    (h : (hypercube 3).Adj w₁ w₂) :
    (hypercube 4).Adj (unproj4 d s w₁) (unproj4 d s w₂) := by
  change hammingDist (unproj4 d s w₁) (unproj4 d s w₂) = 1
  change hammingDist w₁ w₂ = 1 at h
  unfold hammingDist at h ⊢
  have hmap : (Finset.univ.filter fun i : Fin 4 => unproj4 d s w₁ i ≠ unproj4 d s w₂ i) =
      (Finset.univ.filter fun j : Fin 3 => w₁ j ≠ w₂ j).map ⟨d.succAbove, d.succAbove_right_injective⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hne
      by_cases hid : i = d
      · subst hid; simp [unproj4] at hne
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hid
        exact ⟨j, by simpa [unproj4] using hne, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      simpa [unproj4] using hj
  rw [hmap, Finset.card_map, h]

/-- Graph homomorphism lifting Q_3 into slice s of Q_4 at coordinate d. -/
def liftHom (d : Fin 4) (s : Bool) : (hypercube 3) →g (hypercube 4) where
  toFun := unproj4 d s
  map_rel' h := unproj4_adj d s h

lemma liftHom_inj (d : Fin 4) (s : Bool) : Function.Injective (liftHom d s) := by
  intro w₁ w₂ h
  have := congrArg (proj4 d) h
  simpa [liftHom, proj4_unproj4] using this

lemma adj_cross (d : Fin 4) (u : Fin 4 → Bool) (s : Bool) (h : u d ≠ s) :
    (hypercube 4).Adj u (unproj4 d s (proj4 d u)) := by
  change hammingDist u (unproj4 d s (proj4 d u)) = 1
  unfold hammingDist
  have hfilt : (Finset.univ.filter fun i : Fin 4 => u i ≠ unproj4 d s (proj4 d u) i) = {d} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hid : i = d
    · subst hid; simp [unproj4, h]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hid
      simp [unproj4, proj4, Fin.succAbove_ne]
  rw [hfilt, Finset.card_singleton]

/-- Induced 2-1 request on slice s along cut d of Q_4. -/
def induce (σ : Equiv.Perm (Fin 4 → Bool)) (d : Fin 4) (s : Bool) : Fin 8 → Fin 8 :=
  fun y => idx3 (proj4 d (σ.symm (unproj4 d s (vtx 3 y.val))))

lemma induce_is21 (σ : Equiv.Perm (Fin 4 → Bool)) (d : Fin 4) (s : Bool) :
    Is21 (induce σ d s) := by
  intro u
  let S : Finset (Fin 4 → Bool) := {unproj4 d false (vtx 3 u.val), unproj4 d true (vtx 3 u.val)}
  have hcard : (Finset.univ.filter fun y : Fin 8 => induce σ d s y = u).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun y => σ.symm (unproj4 d s (vtx 3 y.val)))
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      have hy : idx3 (proj4 d (σ.symm (unproj4 d s (vtx 3 y.val)))) = u := hy.2
      have hproj : proj4 d (σ.symm (unproj4 d s (vtx 3 y.val))) = vtx 3 u.val := by
        rw [← vtx_idx3 (proj4 d (σ.symm (unproj4 d s (vtx 3 y.val)))), hy]
      have hrec : σ.symm (unproj4 d s (vtx 3 y.val)) =
          unproj4 d (σ.symm (unproj4 d s (vtx 3 y.val)) d) (vtx 3 u.val) := by
        rw [← hproj, unproj4_proj4]
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
      cases hbit : σ.symm (unproj4 d s (vtx 3 y.val)) d
      · left; rwa [hbit] at hrec
      · right; rwa [hbit] at hrec
    · intro y₁ _ y₂ _ heq
      have h1 := σ.symm.injective heq
      have h2 : vtx 3 y₁.val = vtx 3 y₂.val := liftHom_inj d s h1
      have h3 := congrArg idx3 h2
      simpa [idx3_vtx] using h3
  exact le_trans hcard Finset.card_le_two

/-- Cross-first gluing lemma: if both induced 2-1 requests along cut d are routable in Q_3,
    then σ is routable in Q_4. -/
theorem routable_of_cross_first (σ : Equiv.Perm (Fin 4 → Bool)) (d : Fin 4)
    (h0 : Routable21 (induce σ d false)) (h1 : Routable21 (induce σ d true)) :
    IsRoutable 4 σ := by
  obtain ⟨P0, hP0⟩ := h0
  obtain ⟨P1, hP1⟩ := h1
  let P3 : ∀ (s : Bool) (y : Fin 8),
      (hypercube 3).Walk (vtx 3 (induce σ d s y).val) (vtx 3 y.val) :=
    fun s => Bool.rec P0 P1 s
  have hP3 : ∀ (s : Bool) (y₁ y₂ : Fin 8), y₁ ≠ y₂ → (P3 s y₁).darts.Disjoint (P3 s y₂).darts := by
    intro s; cases s
    · exact hP0
    · exact hP1
  -- Construct walk for each u ∈ Q_4
  have hex : ∀ u : Fin 4 → Bool,
      ∃ p : (hypercube 4).Walk u (σ u),
        ∀ e ∈ p.darts,
          (e.fst d ≠ e.snd d ∧ e.fst = u) ∨
          (e.fst d = σ u d ∧ e.snd d = σ u d ∧
            ∃ e₃ ∈ (P3 (σ u d) (idx3 (proj4 d (σ u)))).darts,
              (liftHom d (σ u d)).mapDart e₃ = e) := by
    intro u
    let s := σ u d
    let y := idx3 (proj4 d (σ u))
    have hvy : unproj4 d s (vtx 3 y.val) = σ u := by
      simp only [y, s, vtx_idx3, unproj4_proj4]
    have hind : vtx 3 (induce σ d s y).val = proj4 d u := by
      simp only [induce, vtx_idx3, hvy, Equiv.symm_apply_apply]
    let p_in : (hypercube 4).Walk (unproj4 d s (proj4 d u)) (σ u) :=
      ((P3 s y).map (liftHom d s)).copy (by simp [liftHom, hind]) (by simp [liftHom, hvy])
    have hp_in : ∀ e ∈ p_in.darts,
        e.fst d = s ∧ e.snd d = s ∧
        ∃ e₃ ∈ (P3 s y).darts, (liftHom d s).mapDart e₃ = e := by
      intro e he
      rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_map, List.mem_map] at he
      obtain ⟨e₃, he₃, rfl⟩ := he
      exact ⟨unproj4_at d s e₃.fst, unproj4_at d s e₃.snd, e₃, he₃, rfl⟩
    by_cases hsame : u d = s
    · have hu_eq : u = unproj4 d s (proj4 d u) := by
        rw [← hsame, unproj4_proj4]
      refine ⟨p_in.copy hu_eq.symm rfl, fun e he => ?_⟩
      rw [SimpleGraph.Walk.darts_copy] at he
      exact Or.inr (hp_in e he)
    · refine ⟨SimpleGraph.Walk.cons (adj_cross d u s hsame) p_in, fun e he => ?_⟩
      rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at he
      rcases he with rfl | he
      · left
        refine ⟨?_, rfl⟩
        change u d ≠ unproj4 d s (proj4 d u) d
        rwa [unproj4_at]
      · exact Or.inr (hp_in e he)
  choose P hP using hex
  refine ⟨P, fun u₁ u₂ hne => ?_⟩
  rw [List.disjoint_iff_ne]
  intro e₁ he₁ e₂ he₂ heq
  subst heq
  rcases hP u₁ e₁ he₁ with ⟨hcross₁, hfst₁⟩ | ⟨hslice₁, hsnd₁, d₁, hd₁, hmap₁⟩
  · rcases hP u₂ e₁ he₂ with ⟨_, hfst₂⟩ | ⟨hslice₂, hsnd₂, _⟩
    · exact hne (hfst₁.symm.trans hfst₂)
    · exact hcross₁ (hslice₂.trans hsnd₂.symm)
  · rcases hP u₂ e₁ he₂ with ⟨hcross₂, _⟩ | ⟨hslice₂, _, d₂, hd₂, hmap₂⟩
    · exact hcross₂ (hslice₁.trans hsnd₁.symm)
    · have hs_eq : σ u₁ d = σ u₂ d := hslice₁.symm.trans hslice₂
      have hy_ne : idx3 (proj4 d (σ u₁)) ≠ idx3 (proj4 d (σ u₂)) := by
        intro hy
        apply hne
        apply σ.injective
        have hp : proj4 d (σ u₁) = proj4 d (σ u₂) := by
          rw [← vtx_idx3 (proj4 d (σ u₁)), ← vtx_idx3 (proj4 d (σ u₂)), hy]
        rw [← unproj4_proj4 d (σ u₁), ← unproj4_proj4 d (σ u₂), hs_eq, hp]
      rw [← hs_eq] at hmap₂ hd₂
      have hd_eq : d₁ = d₂ := by
        have heq_m := hmap₁.trans hmap₂.symm
        have hfst : d₁.fst = d₂.fst :=
          liftHom_inj d (σ u₁ d) (congrArg Prod.fst (congrArg SimpleGraph.Dart.toProd heq_m))
        have hsnd : d₁.snd = d₂.snd :=
          liftHom_inj d (σ u₁ d) (congrArg Prod.snd (congrArg SimpleGraph.Dart.toProd heq_m))
        exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
      subst hd_eq
      exact List.disjoint_iff_ne.mp (hP3 (σ u₁ d) _ _ hy_ne) d₁ hd₁ d₁ hd₂ rfl

-- === Section 3: Exception Elimination ===

/-- Encode a 2-1 request on Q_3 as a 24-bit natural number (3 bits per target). -/
def encReq (src : Fin 8 → Fin 8) : ℕ :=
  (src 0).val + (src 1).val * 8 + (src 2).val * 64 + (src 3).val * 512 +
  (src 4).val * 4096 + (src 5).val * 32768 + (src 6).val * 262144 + (src 7).val * 2097152

/-- Extract 3-bit source for target y from 24-bit encoded request r. -/
def get3 (r y : ℕ) : ℕ := Nat.mod (Nat.div r (Nat.pow 8 y)) 8

/-- Check compatibility on a single overlap vertex: shared bits agree, and 4-bit full vertex is fresh. -/
def step01 (r0 r1 y0 y1 seen : ℕ) : ℕ :=
  let p0 := get3 r0 y0
  let p1 := get3 r1 y1
  bif Nat.beq (Nat.div p0 2) (Nat.div p1 2) then
    let full := Nat.add (Nat.mod p1 2) (Nat.add (Nat.mul (Nat.mod p0 2) 2) (Nat.mul (Nat.div p0 2) 4))
    let bit := Nat.pow 2 full
    bif Nat.beq (Nat.land seen bit) 0 then Nat.lor seen bit else 65536
  else 65536

def compat01 (s0 s1 r0 r1 : ℕ) : Bool :=
  let a0 := step01 r0 r1 s1 s0 0
  bif Nat.beq a0 65536 then false else
  let a1 := step01 r0 r1 (Nat.add s1 2) (Nat.add s0 2) a0
  bif Nat.beq a1 65536 then false else
  let a2 := step01 r0 r1 (Nat.add s1 4) (Nat.add s0 4) a1
  bif Nat.beq a2 65536 then false else
  !(Nat.beq (step01 r0 r1 (Nat.add s1 6) (Nat.add s0 6) a2) 65536)

def step02 (r0 r2 y0 y2 seen : ℕ) : ℕ :=
  let p0 := get3 r0 y0
  let p2 := get3 r2 y2
  bif Nat.beq (Nat.mod p0 2) (Nat.mod (Nat.div p2 2) 2) &&
      Nat.beq (Nat.div p0 4) (Nat.div p2 4) then
    let full := Nat.add (Nat.mod p2 2) (Nat.mul p0 2)
    let bit := Nat.pow 2 full
    bif Nat.beq (Nat.land seen bit) 0 then Nat.lor seen bit else 65536
  else 65536

def compat02 (s0 s2 r0 r2 : ℕ) : Bool :=
  let y0 := Nat.mul s2 2
  let a0 := step02 r0 r2 y0 s0 0
  bif Nat.beq a0 65536 then false else
  let a1 := step02 r0 r2 (Nat.add y0 1) (Nat.add s0 2) a0
  bif Nat.beq a1 65536 then false else
  let a2 := step02 r0 r2 (Nat.add y0 4) (Nat.add s0 4) a1
  bif Nat.beq a2 65536 then false else
  !(Nat.beq (step02 r0 r2 (Nat.add y0 5) (Nat.add s0 6) a2) 65536)

def step12 (r1 r2 y1 y2 seen : ℕ) : ℕ :=
  let p1 := get3 r1 y1
  let p2 := get3 r2 y2
  bif Nat.beq (Nat.mod p1 2) (Nat.mod p2 2) &&
      Nat.beq (Nat.div p1 4) (Nat.div p2 4) then
    let full := Nat.add (Nat.mod p2 4) (Nat.mul (Nat.div p1 2) 4)
    let bit := Nat.pow 2 full
    bif Nat.beq (Nat.land seen bit) 0 then Nat.lor seen bit else 65536
  else 65536

def compat12 (s1 s2 r1 r2 : ℕ) : Bool :=
  let y1 := Nat.mul s2 2
  let y2 := Nat.mul s1 2
  let a0 := step12 r1 r2 y1 y2 0
  bif Nat.beq a0 65536 then false else
  let a1 := step12 r1 r2 (Nat.add y1 1) (Nat.add y2 1) a0
  bif Nat.beq a1 65536 then false else
  let a2 := step12 r1 r2 (Nat.add y1 4) (Nat.add y2 4) a1
  bif Nat.beq a2 65536 then false else
  !(Nat.beq (step12 r1 r2 (Nat.add y1 5) (Nat.add y2 5) a2) 65536)

def bad72 : List ℕ := [
  9255807, 5618047, 9251190, 5585206, 8764919, 3095031, 4684663, 3505527,
  9771382, 8857973, 8731131, 4553085, 8727399, 5060726, 4537651, 4569367,
  8755573, 2570597, 2456054, 8723767, 2472277, 2440035, 2963559, 4663415,
  3479895, 4536947, 2440531, 8600055, 1014071, 9714047, 1440103, 997734,
  1423669, 4291959, 1388023, 1391958, 5058943, 867287, 863091, 2390903,
  465791, 473717, 2470391, 375935, 367987, 212351, 1326071, 913783,
  8403315, 1321319, 96613, 4272501, 80149, 76131, 864535, 80339,
  293174, 203063, 356647, 336374, 76919, 272855, 2371958, 276582,
  268595, 372839, 276603, 332157, 269143, 71807, 335989, 332118
]

def allList (f : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => bif f x then allList f xs else false

def checkNoTriple : Bool :=
  allList (fun r0 =>
    allList (fun s0 =>
      allList (fun r1 =>
        allList (fun s1 =>
          bif compat01 s0 s1 r0 r1 then
            allList (fun r2 =>
              allList (fun s2 =>
                !(compat02 s0 s2 r0 r2 && compat12 s1 s2 r1 r2)
              ) [0, 1]
            ) bad72
          else true
        ) [0, 1]
      ) bad72
    ) [0, 1]
  ) bad72

set_option maxRecDepth 100000 in
theorem no_bad_triple : checkNoTriple = true := by decide +kernel


lemma get3_encReq (src : Fin 8 → Fin 8) (y : Fin 8) :
    get3 (encReq src) y.val = (src y).val := by
  have h0 := (src 0).isLt; have h1 := (src 1).isLt; have h2 := (src 2).isLt; have h3 := (src 3).isLt
  have h4 := (src 4).isLt; have h5 := (src 5).isLt; have h6 := (src 6).isLt; have h7 := (src 7).isLt
  fin_cases y
  · change ((encReq src) / 8 ^ 0) % 8 = (src 0).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 1) % 8 = (src 1).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 2) % 8 = (src 2).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 3) % 8 = (src 3).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 4) % 8 = (src 4).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 5) % 8 = (src 5).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 6) % 8 = (src 6).val; simp only [encReq]; norm_num; omega
  · change ((encReq src) / 8 ^ 7) % 8 = (src 7).val; simp only [encReq]; norm_num; omega

lemma bit_eq_01 (u : Fin 4 → Bool) :
    Nat.div (idx3 (proj4 0 u)).val 2 = Nat.div (idx3 (proj4 1 u)).val 2 ∧
    Nat.add (Nat.mod (idx3 (proj4 1 u)).val 2)
      (Nat.add (Nat.mul (Nat.mod (idx3 (proj4 0 u)).val 2) 2)
               (Nat.mul (Nat.div (idx3 (proj4 0 u)).val 2) 4)) = (idx4 u).val := by
  have h : ∀ (b0 b1 b2 b3 : Bool),
    let p0 := (if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0)
    let p1 := (if b0 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0)
    let f  := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    Nat.div p0 2 = Nat.div p1 2 ∧
    Nat.add (Nat.mod p1 2) (Nat.add (Nat.mul (Nat.mod p0 2) 2) (Nat.mul (Nat.div p0 2) 4)) = f := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact h (u 0) (u 1) (u 2) (u 3)

lemma bit_eq_02 (u : Fin 4 → Bool) :
    Nat.mod (idx3 (proj4 0 u)).val 2 = Nat.mod (Nat.div (idx3 (proj4 2 u)).val 2) 2 ∧
    Nat.div (idx3 (proj4 0 u)).val 4 = Nat.div (idx3 (proj4 2 u)).val 4 ∧
    Nat.add (Nat.mod (idx3 (proj4 2 u)).val 2)
      (Nat.mul (idx3 (proj4 0 u)).val 2) = (idx4 u).val := by
  have h : ∀ (b0 b1 b2 b3 : Bool),
    let p0 := (if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0)
    let p2 := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b3 then 4 else 0)
    let f  := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    Nat.mod p0 2 = Nat.mod (Nat.div p2 2) 2 ∧
    Nat.div p0 4 = Nat.div p2 4 ∧
    Nat.add (Nat.mod p2 2) (Nat.mul p0 2) = f := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact h (u 0) (u 1) (u 2) (u 3)

lemma bit_eq_12 (u : Fin 4 → Bool) :
    Nat.mod (idx3 (proj4 1 u)).val 2 = Nat.mod (idx3 (proj4 2 u)).val 2 ∧
    Nat.div (idx3 (proj4 1 u)).val 4 = Nat.div (idx3 (proj4 2 u)).val 4 ∧
    Nat.add (Nat.mod (idx3 (proj4 2 u)).val 4)
      (Nat.mul (Nat.div (idx3 (proj4 1 u)).val 2) 4) = (idx4 u).val := by
  have h : ∀ (b0 b1 b2 b3 : Bool),
    let p1 := (if b0 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0)
    let p2 := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b3 then 4 else 0)
    let f  := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    Nat.mod p1 2 = Nat.mod p2 2 ∧
    Nat.div p1 4 = Nat.div p2 4 ∧
    Nat.add (Nat.mod p2 4) (Nat.mul (Nat.div p1 2) 4) = f := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact h (u 0) (u 1) (u 2) (u 3)

lemma mkV4_ne_of_idx {v₁ v₂ : Fin 4 → Bool} (h : v₁ ≠ v₂) :
    (idx4 v₁).val ≠ (idx4 v₂).val := by
  intro heq
  apply h
  rw [← vtx_idx4 v₁, ← vtx_idx4 v₂, heq]

lemma shiftLeft_and_zero {a b : ℕ} (h : a ≠ b) :
    ((1 <<< a) &&& (1 <<< b)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases ha : a ≤ i
  · by_cases hb : b ≤ i
    · have h1 : (1 : ℕ).testBit (i - a) = decide (i - a = 0) := by
        cases hia : i - a with | zero => rfl | succ k => simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, bne_eq_false_iff_eq]; have hle : 1 / 2 ^ k ≤ 1 := Nat.div_le_self _ _; have hz : 1 / 2 ^ k / 2 = 0 := Nat.div_eq_of_lt (by omega); simp [hz]
      have h2 : (1 : ℕ).testBit (i - b) = decide (i - b = 0) := by
        cases hib : i - b with | zero => rfl | succ k => simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, bne_eq_false_iff_eq]; have hle : 1 / 2 ^ k ≤ 1 := Nat.div_le_self _ _; have hz : 1 / 2 ^ k / 2 = 0 := Nat.div_eq_of_lt (by omega); simp [hz]
      simp only [ha, hb, decide_true, Bool.true_and, h1, h2]
      by_cases hia : i - a = 0 <;> by_cases hib : i - b = 0
      · exfalso; apply h; omega
      · simp [hia, hib]
      · simp [hia, hib]
      · simp [hia, hib]
    · simp [hb]
  · simp [ha]

lemma bit_lt_65536 (k : Fin 16) : (1 <<< k.val) < 65536 := by
  fin_cases k <;> decide

lemma or_lt_65536 {a b : ℕ} (ha : a < 65536) (hb : b < 65536) : (a ||| b) < 65536 :=
  Nat.or_lt_two_pow (n := 16) ha hb

lemma step01_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s0 s1 : Bool) (a b : Bool) (seen : ℕ)
    (hfresh : (seen &&& (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => a | ⟨3, _⟩ => b))).val)) = 0) :
    step01 (encReq (induce σ 0 s0)) (encReq (induce σ 1 s1))
      ((if s1 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0))
      ((if s0 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0)) seen =
    (seen ||| (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => a | ⟨3, _⟩ => b))).val)) := by
  set v : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => a | ⟨3, _⟩ => b
  set u := σ.symm v
  let y0 : Fin 8 := ⟨(if s1 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0), by
    cases s1 <;> cases a <;> cases b <;> decide⟩
  let y1 : Fin 8 := ⟨(if s0 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0), by
    cases s0 <;> cases a <;> cases b <;> decide⟩
  have hv0 : unproj4 0 s0 (vtx 3 y0.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y0, v] <;>
    cases s0 <;> cases s1 <;> cases a <;> cases b <;> decide
  have hv1 : unproj4 1 s1 (vtx 3 y1.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y1, v] <;>
    cases s0 <;> cases s1 <;> cases a <;> cases b <;> decide
  have hp0 : get3 (encReq (induce σ 0 s0)) y0.val = (idx3 (proj4 0 u)).val := by
    rw [get3_encReq]; simp [induce, hv0, u]
  have hp1 : get3 (encReq (induce σ 1 s1)) y1.val = (idx3 (proj4 1 u)).val := by
    rw [get3_encReq]; simp [induce, hv1, u]
  unfold step01
  change (bif Nat.beq (Nat.div (get3 (encReq (induce σ 0 s0)) y0.val) 2)
                      (Nat.div (get3 (encReq (induce σ 1 s1)) y1.val) 2) then _ else _) = _
  rw [hp0, hp1]
  obtain ⟨hsh, hfull⟩ := bit_eq_01 u
  rw [hsh, Nat.beq_refl, cond_true]
  dsimp only
  rw [← hsh, hfull]
  have hpow : Nat.pow 2 (idx4 u).val = 1 <<< (idx4 u).val := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hfr : Nat.beq (Nat.land seen (1 <<< (idx4 u).val)) 0 = true := by
    change Nat.beq (seen &&& (1 <<< (idx4 u).val)) 0 = true; rw [hfresh]; rfl
  rw [hfr, cond_true]; rfl

lemma step02_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s0 s2 : Bool) (a b : Bool) (seen : ℕ)
    (hfresh : (seen &&& (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => a | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b))).val)) = 0) :
    step02 (encReq (induce σ 0 s0)) (encReq (induce σ 2 s2))
      ((if a then 1 else 0) + (if s2 then 2 else 0) + (if b then 4 else 0))
      ((if s0 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0)) seen =
    (seen ||| (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => a | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b))).val)) := by
  set v : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => a | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b
  set u := σ.symm v
  let y0 : Fin 8 := ⟨(if a then 1 else 0) + (if s2 then 2 else 0) + (if b then 4 else 0), by
    cases a <;> cases s2 <;> cases b <;> decide⟩
  let y2 : Fin 8 := ⟨(if s0 then 1 else 0) + (if a then 2 else 0) + (if b then 4 else 0), by
    cases s0 <;> cases a <;> cases b <;> decide⟩
  have hv0 : unproj4 0 s0 (vtx 3 y0.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y0, v] <;>
    cases s0 <;> cases a <;> cases s2 <;> cases b <;> decide
  have hv2 : unproj4 2 s2 (vtx 3 y2.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y2, v] <;>
    cases s0 <;> cases a <;> cases s2 <;> cases b <;> decide
  have hp0 : get3 (encReq (induce σ 0 s0)) y0.val = (idx3 (proj4 0 u)).val := by
    rw [get3_encReq]; simp [induce, hv0, u]
  have hp2 : get3 (encReq (induce σ 2 s2)) y2.val = (idx3 (proj4 2 u)).val := by
    rw [get3_encReq]; simp [induce, hv2, u]
  unfold step02
  change (bif Nat.beq (Nat.mod (get3 (encReq (induce σ 0 s0)) y0.val) 2)
                      (Nat.mod (Nat.div (get3 (encReq (induce σ 2 s2)) y2.val) 2) 2) &&
              Nat.beq (Nat.div (get3 (encReq (induce σ 0 s0)) y0.val) 4)
                      (Nat.div (get3 (encReq (induce σ 2 s2)) y2.val) 4) then _ else _) = _
  rw [hp0, hp2]
  obtain ⟨hsh1, hsh2, hfull⟩ := bit_eq_02 u
  rw [hsh1, hsh2, Nat.beq_refl, Nat.beq_refl, Bool.and_self, cond_true]
  dsimp only
  rw [hfull]
  have hpow : Nat.pow 2 (idx4 u).val = 1 <<< (idx4 u).val := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hfr : Nat.beq (Nat.land seen (1 <<< (idx4 u).val)) 0 = true := by
    change Nat.beq (seen &&& (1 <<< (idx4 u).val)) 0 = true; rw [hfresh]; rfl
  rw [hfr, cond_true]; rfl

lemma step12_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s1 s2 : Bool) (a b : Bool) (seen : ℕ)
    (hfresh : (seen &&& (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b))).val)) = 0) :
    step12 (encReq (induce σ 1 s1)) (encReq (induce σ 2 s2))
      ((if a then 1 else 0) + (if s2 then 2 else 0) + (if b then 4 else 0))
      ((if a then 1 else 0) + (if s1 then 2 else 0) + (if b then 4 else 0)) seen =
    (seen ||| (1 <<< (idx4 (σ.symm (fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b))).val)) := by
  set v : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b
  set u := σ.symm v
  let y1 : Fin 8 := ⟨(if a then 1 else 0) + (if s2 then 2 else 0) + (if b then 4 else 0), by
    cases a <;> cases s2 <;> cases b <;> decide⟩
  let y2 : Fin 8 := ⟨(if a then 1 else 0) + (if s1 then 2 else 0) + (if b then 4 else 0), by
    cases a <;> cases s1 <;> cases b <;> decide⟩
  have hv1 : unproj4 1 s1 (vtx 3 y1.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y1, v] <;>
    cases a <;> cases s1 <;> cases s2 <;> cases b <;> decide
  have hv2 : unproj4 2 s2 (vtx 3 y2.val) = v := by
    funext i; fin_cases i <;> simp only [unproj4, y2, v] <;>
    cases a <;> cases s1 <;> cases s2 <;> cases b <;> decide
  have hp1 : get3 (encReq (induce σ 1 s1)) y1.val = (idx3 (proj4 1 u)).val := by
    rw [get3_encReq]; simp [induce, hv1, u]
  have hp2 : get3 (encReq (induce σ 2 s2)) y2.val = (idx3 (proj4 2 u)).val := by
    rw [get3_encReq]; simp [induce, hv2, u]
  unfold step12
  change (bif Nat.beq (Nat.mod (get3 (encReq (induce σ 1 s1)) y1.val) 2)
                      (Nat.mod (get3 (encReq (induce σ 2 s2)) y2.val) 2) &&
              Nat.beq (Nat.div (get3 (encReq (induce σ 1 s1)) y1.val) 4)
                      (Nat.div (get3 (encReq (induce σ 2 s2)) y2.val) 4) then _ else _) = _
  rw [hp1, hp2]
  obtain ⟨hsh1, hsh2, hfull⟩ := bit_eq_12 u
  rw [hsh1, hsh2, Nat.beq_refl, Nat.beq_refl, Bool.and_self, cond_true]
  dsimp only
  rw [hfull]
  have hpow : Nat.pow 2 (idx4 u).val = 1 <<< (idx4 u).val := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hfr : Nat.beq (Nat.land seen (1 <<< (idx4 u).val)) 0 = true := by
    change Nat.beq (seen &&& (1 <<< (idx4 u).val)) 0 = true; rw [hfresh]; rfl
  rw [hfr, cond_true]; rfl

lemma beq_65536_false {n : ℕ} (h : n < 65536) : Nat.beq n 65536 = false := by
  cases hb : Nat.beq n 65536
  · rfl
  · exfalso; have := Nat.eq_of_beq_eq_true hb; omega

lemma compat01_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s0 s1 : Bool) :
    compat01 (if s0 then 1 else 0) (if s1 then 1 else 0)
      (encReq (induce σ 0 s0)) (encReq (induce σ 1 s1)) = true := by
  let f (a b : Bool) : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => s1 | ⟨2, _⟩ => a | ⟨3, _⟩ => b
  let k (a b : Bool) : Fin 16 := idx4 (σ.symm (f a b))
  have hne : ∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → (k a₁ b₁).val ≠ (k a₂ b₂).val := by
    intro a₁ b₁ a₂ b₂ h
    apply mkV4_ne_of_idx
    intro heq
    have hf := σ.symm.injective heq
    apply h
    have h2 := congrFun hf 2
    have h3 := congrFun hf 3
    simp only [f] at h2 h3
    exact Prod.ext h2 h3
  have hs0 := step01_of_perm σ s0 s1 false false 0 (by simp)
  have hs1 := step01_of_perm σ s0 s1 true false (0 ||| (1 <<< (k false false).val)) (by
    rw [Nat.zero_or]; exact shiftLeft_and_zero (hne false false true false (by decide)))
  have hs2 := step01_of_perm σ s0 s1 false true ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false false true (by decide)),
      shiftLeft_and_zero (hne true false false true (by decide))]; rfl)
  have hs3 := step01_of_perm σ s0 s1 true true
    (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false true true (by decide)),
      shiftLeft_and_zero (hne true false true true (by decide)),
      shiftLeft_and_zero (hne false true true true (by decide))]; rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs0 hs1 hs2 hs3
  have hl0 : (0 ||| (1 <<< (k false false).val)) < 65536 := by
    rw [Nat.zero_or]; exact bit_lt_65536 _
  have hl1 : ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) < 65536 :=
    or_lt_65536 hl0 (bit_lt_65536 _)
  have hl2 : (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) < 65536 :=
    or_lt_65536 hl1 (bit_lt_65536 _)
  have hl3 : ((((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) ||| (1 <<< (k true true).val)) < 65536 :=
    or_lt_65536 hl2 (bit_lt_65536 _)
  unfold compat01
  dsimp only
  rw [hs0, beq_65536_false hl0, cond_false]
  change (bif Nat.beq (step01 _ _ ((if s1 then 1 else 0) + 2) ((if s0 then 1 else 0) + 2) _) 65536 then false else _) = true
  rw [hs1, beq_65536_false hl1, cond_false]
  change (bif Nat.beq (step01 _ _ ((if s1 then 1 else 0) + 4) ((if s0 then 1 else 0) + 4) _) 65536 then false else _) = true
  rw [hs2, beq_65536_false hl2, cond_false]
  change (!(Nat.beq (step01 _ _ ((if s1 then 1 else 0) + 2 + 4) ((if s0 then 1 else 0) + 2 + 4) _) 65536)) = true
  rw [hs3, beq_65536_false hl3]; rfl

lemma compat02_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s0 s2 : Bool) :
    compat02 (if s0 then 1 else 0) (if s2 then 1 else 0)
      (encReq (induce σ 0 s0)) (encReq (induce σ 2 s2)) = true := by
  let f (a b : Bool) : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => s0 | ⟨1, _⟩ => a | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b
  let k (a b : Bool) : Fin 16 := idx4 (σ.symm (f a b))
  have hne : ∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → (k a₁ b₁).val ≠ (k a₂ b₂).val := by
    intro a₁ b₁ a₂ b₂ h
    apply mkV4_ne_of_idx
    intro heq
    have hf := σ.symm.injective heq
    apply h
    have h1 := congrFun hf 1
    have h3 := congrFun hf 3
    simp only [f] at h1 h3
    exact Prod.ext h1 h3
  have hs0 := step02_of_perm σ s0 s2 false false 0 (by simp)
  have hs1 := step02_of_perm σ s0 s2 true false (0 ||| (1 <<< (k false false).val)) (by
    rw [Nat.zero_or]; exact shiftLeft_and_zero (hne false false true false (by decide)))
  have hs2 := step02_of_perm σ s0 s2 false true ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false false true (by decide)),
      shiftLeft_and_zero (hne true false false true (by decide))]; rfl)
  have hs3 := step02_of_perm σ s0 s2 true true
    (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false true true (by decide)),
      shiftLeft_and_zero (hne true false true true (by decide)),
      shiftLeft_and_zero (hne false true true true (by decide))]; rfl)
  have hl0 : (0 ||| (1 <<< (k false false).val)) < 65536 := by
    rw [Nat.zero_or]; exact bit_lt_65536 _
  have hl1 : ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) < 65536 :=
    or_lt_65536 hl0 (bit_lt_65536 _)
  have hl2 : (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) < 65536 :=
    or_lt_65536 hl1 (bit_lt_65536 _)
  have hl3 : ((((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) ||| (1 <<< (k true true).val)) < 65536 :=
    or_lt_65536 hl2 (bit_lt_65536 _)
  have hsh2 : Nat.mul (if s2 then 1 else 0) 2 = (if s2 then 2 else 0) := by cases s2 <;> rfl
  have h01 : Nat.add (if s2 then 2 else 0) 1 = (1 + if s2 then 2 else 0) := by cases s2 <;> rfl
  have h04 : Nat.add (if s2 then 2 else 0) 4 = ((if s2 then 2 else 0) + 4) := rfl
  have h05 : Nat.add (if s2 then 2 else 0) 5 = (1 + (if s2 then 2 else 0) + 4) := by cases s2 <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hs0 hs1 hs2 hs3
  unfold compat02
  dsimp only
  rw [hsh2, hs0, beq_65536_false hl0, cond_false, h01]
  change (bif Nat.beq (step02 _ _ (1 + if s2 then 2 else 0) ((if s0 then 1 else 0) + 2) _) 65536 then false else _) = true
  rw [hs1, beq_65536_false hl1, cond_false, h04]
  change (bif Nat.beq (step02 _ _ ((if s2 then 2 else 0) + 4) ((if s0 then 1 else 0) + 4) _) 65536 then false else _) = true
  rw [hs2, beq_65536_false hl2, cond_false, h05]
  change (!(Nat.beq (step02 _ _ (1 + (if s2 then 2 else 0) + 4) ((if s0 then 1 else 0) + 2 + 4) _) 65536)) = true
  rw [hs3, beq_65536_false hl3]; rfl

lemma compat12_of_perm (σ : Equiv.Perm (Fin 4 → Bool)) (s1 s2 : Bool) :
    compat12 (if s1 then 1 else 0) (if s2 then 1 else 0)
      (encReq (induce σ 1 s1)) (encReq (induce σ 2 s2)) = true := by
  let f (a b : Bool) : Fin 4 → Bool := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => s1 | ⟨2, _⟩ => s2 | ⟨3, _⟩ => b
  let k (a b : Bool) : Fin 16 := idx4 (σ.symm (f a b))
  have hne : ∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → (k a₁ b₁).val ≠ (k a₂ b₂).val := by
    intro a₁ b₁ a₂ b₂ h
    apply mkV4_ne_of_idx
    intro heq
    have hf := σ.symm.injective heq
    apply h
    have h0 := congrFun hf 0
    have h3 := congrFun hf 3
    simp only [f] at h0 h3
    exact Prod.ext h0 h3
  have hs0 := step12_of_perm σ s1 s2 false false 0 (by simp)
  have hs1 := step12_of_perm σ s1 s2 true false (0 ||| (1 <<< (k false false).val)) (by
    rw [Nat.zero_or]; exact shiftLeft_and_zero (hne false false true false (by decide)))
  have hs2 := step12_of_perm σ s1 s2 false true ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false false true (by decide)),
      shiftLeft_and_zero (hne true false false true (by decide))]; rfl)
  have hs3 := step12_of_perm σ s1 s2 true true
    (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) (by
    rw [Nat.zero_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
      shiftLeft_and_zero (hne false false true true (by decide)),
      shiftLeft_and_zero (hne true false true true (by decide)),
      shiftLeft_and_zero (hne false true true true (by decide))]; rfl)
  have hl0 : (0 ||| (1 <<< (k false false).val)) < 65536 := by
    rw [Nat.zero_or]; exact bit_lt_65536 _
  have hl1 : ((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) < 65536 :=
    or_lt_65536 hl0 (bit_lt_65536 _)
  have hl2 : (((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) < 65536 :=
    or_lt_65536 hl1 (bit_lt_65536 _)
  have hl3 : ((((0 ||| (1 <<< (k false false).val)) ||| (1 <<< (k true false).val)) ||| (1 <<< (k false true).val)) ||| (1 <<< (k true true).val)) < 65536 :=
    or_lt_65536 hl2 (bit_lt_65536 _)
  have hsh1 : Nat.mul (if s1 then 1 else 0) 2 = (if s1 then 2 else 0) := by cases s1 <;> rfl
  have hsh2 : Nat.mul (if s2 then 1 else 0) 2 = (if s2 then 2 else 0) := by cases s2 <;> rfl
  have ha1 : Nat.add (if s1 then 2 else 0) 1 = (1 + if s1 then 2 else 0) := by cases s1 <;> rfl
  have ha2 : Nat.add (if s2 then 2 else 0) 1 = (1 + if s2 then 2 else 0) := by cases s2 <;> rfl
  have hb1 : Nat.add (if s1 then 2 else 0) 5 = (1 + (if s1 then 2 else 0) + 4) := by cases s1 <;> rfl
  have hb2 : Nat.add (if s2 then 2 else 0) 5 = (1 + (if s2 then 2 else 0) + 4) := by cases s2 <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hs0 hs1 hs2 hs3
  unfold compat12
  dsimp only
  rw [hsh1, hsh2, hs0, beq_65536_false hl0, cond_false, ha1, ha2]
  rw [hs1, beq_65536_false hl1, cond_false]
  change (bif Nat.beq (step12 _ _ ((if s2 then 2 else 0) + 4) ((if s1 then 2 else 0) + 4) _) 65536 then false else _) = true
  rw [hs2, beq_65536_false hl2, cond_false, hb1, hb2]
  rw [hs3, beq_65536_false hl3]; rfl

lemma allList_mem {f : ℕ → Bool} {l : List ℕ} (h : allList f l = true) :
    ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    unfold allList at h
    cases ha : f a
    · simp [ha] at h
    · rw [ha, cond_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx

/-- Every permutation of Q_4 has a cut d ∈ {0, 1, 2} where both induced 2-1 requests avoid bad72. -/
theorem exists_good_cut (σ : Equiv.Perm (Fin 4 → Bool)) :
    ∃ d : Fin 4, encReq (induce σ d false) ∉ bad72 ∧ encReq (induce σ d true) ∉ bad72 := by
  by_contra h
  push Not at h
  have hbad : ∀ d : Fin 4, ∃ s : Bool, encReq (induce σ d s) ∈ bad72 := by
    intro d
    by_cases h0 : encReq (induce σ d false) ∈ bad72
    · exact ⟨false, h0⟩
    · exact ⟨true, h d h0⟩
  obtain ⟨s0, hr0⟩ := hbad 0
  obtain ⟨s1, hr1⟩ := hbad 1
  obtain ⟨s2, hr2⟩ := hbad 2
  have hs0_mem : (if s0 then 1 else 0) ∈ ([0, 1] : List ℕ) := by cases s0 <;> simp
  have hs1_mem : (if s1 then 1 else 0) ∈ ([0, 1] : List ℕ) := by cases s1 <;> simp
  have hs2_mem : (if s2 then 1 else 0) ∈ ([0, 1] : List ℕ) := by cases s2 <;> simp
  have h1 := allList_mem no_bad_triple _ hr0
  have h2 := allList_mem h1 _ hs0_mem
  have h3 := allList_mem h2 _ hr1
  have h4 := allList_mem h3 _ hs1_mem
  rw [compat01_of_perm σ s0 s1, cond_true] at h4
  have h5 := allList_mem h4 _ hr2
  have h6 := allList_mem h5 _ hs2_mem
  rw [compat02_of_perm σ s0 s2, compat12_of_perm σ s1 s2] at h6
  simp at h6


/-- Complete reduction of Szymanski n=4 (H1) to Q3 2-1 routability outside bad72. -/
theorem h1_of_q3_21
    (hq3 : ∀ src : Fin 8 → Fin 8, Is21 src → encReq src ∉ bad72 → Routable21 src) :
    OMA.R_wp_szymanski_s_conjecture_R1_H2_R1.H1 := by
  intro σ _ _
  obtain ⟨d, h0, h1⟩ := exists_good_cut σ
  exact routable_of_cross_first σ d
    (hq3 (induce σ d false) (induce_is21 σ d false) h0)
    (hq3 (induce σ d true) (induce_is21 σ d true) h1)


-- === Section 4: Aut(Q_3) Invariance & Canonicalization ===

/-- Hamming distance between two Q_3 vertices given by Fin 8 indices. -/
def dist3 (a b : Fin 8) : ℕ := hammingDist (vtx 3 a.val) (vtx 3 b.val)

/-- The 6 bit-permutations of Fin 3. -/
def perm3Fun : Fin 6 → Fin 3 → Fin 3
  | ⟨0, _⟩ => fun i => i
  | ⟨1, _⟩ => ![0, 2, 1]
  | ⟨2, _⟩ => ![1, 0, 2]
  | ⟨3, _⟩ => ![1, 2, 0]
  | ⟨4, _⟩ => ![2, 0, 1]
  | ⟨5, _⟩ => ![2, 1, 0]

def perm3InvIdx : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩

def perm3 (pi : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := perm3Fun pi
  invFun := perm3Fun (perm3InvIdx pi)
  left_inv i := by fin_cases pi <;> fin_cases i <;> rfl
  right_inv i := by fin_cases pi <;> fin_cases i <;> rfl

/-- Automorphism of Q_3 given by XOR mask m and bit permutation p. -/
def autV (m : Fin 8) (p : Equiv.Perm (Fin 3)) : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun v := fun i => xor (v (p i)) (m.val.testBit (p i).val)
  invFun w := fun j => xor (w (p.symm j)) (m.val.testBit j.val)
  left_inv v := by
    funext j
    simp only [Equiv.apply_symm_apply]
    cases v j <;> cases m.val.testBit j.val <;> rfl
  right_inv w := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases w i <;> cases m.val.testBit (p i).val <;> rfl

lemma autV_hammingDist (m : Fin 8) (p : Equiv.Perm (Fin 3)) (u v : Fin 3 → Bool) :
    hammingDist (autV m p u) (autV m p v) = hammingDist u v := by
  unfold hammingDist
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hi.2
    simp only [autV, Equiv.coe_fn_mk, heq]
  · intro i₁ _ i₂ _ h
    exact p.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨p.symm j, ?_, p.apply_symm_apply j⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [autV, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    intro heq
    apply hj.2
    cases hu : u j <;> cases hv : v j <;> cases hm : m.val.testBit j.val <;> simp_all

/-- Inverse graph homomorphism for autV m p. -/
def autHomSymm (m : Fin 8) (p : Equiv.Perm (Fin 3)) : (hypercube 3) →g (hypercube 3) where
  toFun := (autV m p).symm
  map_rel' {w₁ w₂} h := by
    change hammingDist ((autV m p).symm w₁) ((autV m p).symm w₂) = 1
    change hammingDist w₁ w₂ = 1 at h
    rw [← autV_hammingDist m p]
    simpa using h

/-- Automorphism of Fin 8 induced by autV m p. -/
def autIdx (m : Fin 8) (p : Equiv.Perm (Fin 3)) : Fin 8 ≃ Fin 8 where
  toFun x := idx3 (autV m p (vtx 3 x.val))
  invFun y := idx3 ((autV m p).symm (vtx 3 y.val))
  left_inv x := by simp [vtx_idx3, idx3_vtx]
  right_inv y := by simp [vtx_idx3, idx3_vtx]

/-- Conjugate a 2-1 request on Q_3 by autIdx m p. -/
def conjSrc (m : Fin 8) (p : Equiv.Perm (Fin 3)) (src : Fin 8 → Fin 8) : Fin 8 → Fin 8 :=
  fun t => autIdx m p (src ((autIdx m p).symm t))

lemma is21_conjSrc (m : Fin 8) (p : Equiv.Perm (Fin 3)) {src : Fin 8 → Fin 8} (h : Is21 src) :
    Is21 (conjSrc m p src) := by
  intro u
  have hcard : (Finset.univ.filter fun t : Fin 8 => conjSrc m p src t = u).card =
      (Finset.univ.filter fun t : Fin 8 => src t = (autIdx m p).symm u).card := by
    apply Finset.card_bij (fun t _ => (autIdx m p).symm t)
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have htu : autIdx m p (src ((autIdx m p).symm t)) = u := ht.2
      rw [← htu, Equiv.symm_apply_apply]
    · intro t₁ _ t₂ _ heq
      exact (autIdx m p).symm.injective heq
    · intro t' ht'
      rw [Finset.mem_filter] at ht'
      refine ⟨autIdx m p t', ?_, Equiv.symm_apply_apply _ _⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change autIdx m p (src ((autIdx m p).symm (autIdx m p t'))) = u
      rw [Equiv.symm_apply_apply, ht'.2, Equiv.apply_symm_apply]
  rw [hcard]
  exact h ((autIdx m p).symm u)

lemma routable21_of_conjSrc (m : Fin 8) (p : Equiv.Perm (Fin 3)) {src : Fin 8 → Fin 8}
    (h : Routable21 (conjSrc m p src)) : Routable21 src := by
  obtain ⟨P', hP'⟩ := h
  refine ⟨fun t =>
    ((P' (autIdx m p t)).map (autHomSymm m p)).copy
      (by simp [autHomSymm, conjSrc, autIdx, vtx_idx3, idx3_vtx])
      (by simp [autHomSymm, autIdx, vtx_idx3]), ?_⟩
  intro t₁ t₂ hne
  rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_copy,
      SimpleGraph.Walk.darts_map, SimpleGraph.Walk.darts_map]
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [List.mem_map] at hd₁ hd₂
  obtain ⟨e₁, he₁, rfl⟩ := hd₁
  obtain ⟨e₂, he₂, rfl⟩ := hd₂
  have he_eq : e₁ = e₂ := SimpleGraph.Dart.ext _ _ (Prod.ext
    ((autV m p).symm.injective (congrArg (fun d => d.fst) heq))
    ((autV m p).symm.injective (congrArg (fun d => d.snd) heq)))
  subst he_eq
  exact List.disjoint_iff_ne.mp (hP' (autIdx m p t₁) (autIdx m p t₂)
    (fun h => hne ((autIdx m p).injective h))) e₁ he₁ e₁ he₂ rfl

lemma dist3_conjSrc (m : Fin 8) (p : Equiv.Perm (Fin 3)) (src : Fin 8 → Fin 8) (t : Fin 8) :
    dist3 (conjSrc m p src t) t = dist3 (src ((autIdx m p).symm t)) ((autIdx m p).symm t) := by
  unfold dist3 conjSrc
  simp only [autIdx, Equiv.coe_fn_mk, vtx_idx3]
  have ht : vtx 3 t.val = autV m p (vtx 3 ((autIdx m p).symm t).val) := by
    simp [autIdx, vtx_idx3]
  conv_lhs => rw [ht]
  exact autV_hammingDist m p _ _

/-- Bit-level permutation of a 3-bit natural number. -/
def permBits (x p0 p1 p2 : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.div x (Nat.pow 2 p0)) 2)
    (Nat.add (Nat.mul (Nat.mod (Nat.div x (Nat.pow 2 p1)) 2) 2)
             (Nat.mul (Nat.mod (Nat.div x (Nat.pow 2 p2)) 2) 4))

def autNat (m pi x : ℕ) : ℕ :=
  let y := Nat.xor x m
  match pi with
  | 0 => y
  | 1 => permBits y 0 2 1
  | 2 => permBits y 1 0 2
  | 3 => permBits y 1 2 0
  | 4 => permBits y 2 0 1
  | _ => permBits y 2 1 0

def autNatInv (m pi y : ℕ) : ℕ :=
  let z := match pi with
    | 0 => y
    | 1 => permBits y 0 2 1
    | 2 => permBits y 1 0 2
    | 3 => permBits y 2 0 1
    | 4 => permBits y 1 2 0
    | _ => permBits y 2 1 0
  Nat.xor z m

lemma autNat_eq (m : Fin 8) (pi : Fin 6) (x : Fin 8) :
    autNat m.val pi.val x.val = (autIdx m (perm3 pi) x).val := by
  revert m pi x; decide +kernel

lemma autNatInv_eq (m : Fin 8) (pi : Fin 6) (y : Fin 8) :
    autNatInv m.val pi.val y.val = ((autIdx m (perm3 pi)).symm y).val := by
  revert m pi y; decide +kernel

def conjEnc (m pi r : ℕ) : ℕ :=
  autNat m pi (get3 r (autNatInv m pi 0)) +
  autNat m pi (get3 r (autNatInv m pi 1)) * 8 +
  autNat m pi (get3 r (autNatInv m pi 2)) * 64 +
  autNat m pi (get3 r (autNatInv m pi 3)) * 512 +
  autNat m pi (get3 r (autNatInv m pi 4)) * 4096 +
  autNat m pi (get3 r (autNatInv m pi 5)) * 32768 +
  autNat m pi (get3 r (autNatInv m pi 6)) * 262144 +
  autNat m pi (get3 r (autNatInv m pi 7)) * 2097152

lemma conjEnc_encReq (m : Fin 8) (pi : Fin 6) (src : Fin 8 → Fin 8) :
    conjEnc m.val pi.val (encReq src) = encReq (conjSrc m (perm3 pi) src) := by
  have h : ∀ y : Fin 8, autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val y.val)) =
      (conjSrc m (perm3 pi) src y).val := by
    intro y
    rw [autNatInv_eq, get3_encReq, autNat_eq]
    rfl
  have h0 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 0)) = (conjSrc m (perm3 pi) src 0).val := h 0
  have h1 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 1)) = (conjSrc m (perm3 pi) src 1).val := h 1
  have h2 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 2)) = (conjSrc m (perm3 pi) src 2).val := h 2
  have h3 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 3)) = (conjSrc m (perm3 pi) src 3).val := h 3
  have h4 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 4)) = (conjSrc m (perm3 pi) src 4).val := h 4
  have h5 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 5)) = (conjSrc m (perm3 pi) src 5).val := h 5
  have h6 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 6)) = (conjSrc m (perm3 pi) src 6).val := h 6
  have h7 : autNat m.val pi.val (get3 (encReq src) (autNatInv m.val pi.val 7)) = (conjSrc m (perm3 pi) src 7).val := h 7
  unfold conjEnc
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

def memListNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => bif Nat.beq x y then true else memListNat x ys

lemma mem_of_memListNat {x : ℕ} {l : List ℕ} (h : memListNat x l = true) : x ∈ l := by
  induction l with
  | nil => simp [memListNat] at h
  | cons y ys ih =>
    unfold memListNat at h
    cases hxy : Nat.beq x y
    · rw [hxy, cond_false] at h
      exact List.mem_cons_of_mem y (ih h)
    · rw [Nat.eq_of_beq_eq_true hxy]
      exact List.mem_cons_self

set_option maxRecDepth 100000 in
theorem bad72_aut_closed :
    allList (fun r =>
      allList (fun m =>
        allList (fun pi => memListNat (conjEnc m pi r) bad72) [0, 1, 2, 3, 4, 5]
      ) [0, 1, 2, 3, 4, 5, 6, 7]
    ) bad72 = true := by decide +kernel

lemma autIdx_inv_eq (m : Fin 8) (pi : Fin 6) (x : Fin 8) :
    (autIdx m (perm3 pi)).symm x = autIdx (autIdx 0 (perm3 pi) m) (perm3 (perm3InvIdx pi)) x := by
  revert m pi x; decide +kernel

lemma conjSrc_inv (m : Fin 8) (pi : Fin 6) (src : Fin 8 → Fin 8) :
    conjSrc (autIdx 0 (perm3 pi) m) (perm3 (perm3InvIdx pi)) (conjSrc m (perm3 pi) src) = src := by
  funext t
  unfold conjSrc
  have h1 : (autIdx (autIdx 0 (perm3 pi) m) (perm3 (perm3InvIdx pi))).symm t =
      autIdx m (perm3 pi) t := by
    apply (autIdx (autIdx 0 (perm3 pi) m) (perm3 (perm3InvIdx pi))).injective
    rw [Equiv.apply_symm_apply, ← autIdx_inv_eq, Equiv.symm_apply_apply]
  rw [h1, Equiv.symm_apply_apply, ← autIdx_inv_eq, Equiv.symm_apply_apply]

lemma not_bad72_conjSrc (m : Fin 8) (pi : Fin 6) {src : Fin 8 → Fin 8}
    (h : encReq src ∉ bad72) : encReq (conjSrc m (perm3 pi) src) ∉ bad72 := by
  intro hmem
  apply h
  let m' := autIdx 0 (perm3 pi) m
  let pi' := perm3InvIdx pi
  have hm' : m'.val ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
    have := m'.isLt; simp; omega
  have hpi' : pi'.val ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) := by
    have := pi'.isLt; simp; omega
  have h1 := allList_mem bad72_aut_closed _ hmem
  have h2 := allList_mem h1 _ hm'
  have h3 := allList_mem h2 _ hpi'
  have h4 := mem_of_memListNat h3
  rw [conjEnc_encReq, conjSrc_inv] at h4
  exact h4

/-- Case dmax ≤ 1: every target is at distance ≤ 1 from its source, hence trivially routable. -/
lemma routable21_of_dist_le_one {src : Fin 8 → Fin 8} (h : ∀ t : Fin 8, dist3 (src t) t ≤ 1) :
    Routable21 src := by
  let mkWalk : ∀ t : Fin 8, (hypercube 3).Walk (vtx 3 (src t).val) (vtx 3 t.val) := fun t =>
    if heq : src t = t then
      SimpleGraph.Walk.nil.copy (by rw [heq]) rfl
    else
      have hadj : (hypercube 3).Adj (vtx 3 (src t).val) (vtx 3 t.val) := by
        change hammingDist (vtx 3 (src t).val) (vtx 3 t.val) = 1
        have hle := h t
        unfold dist3 at hle
        have hpos : 0 < hammingDist (vtx 3 (src t).val) (vtx 3 t.val) := by
          by_contra h0
          push Not at h0
          have hzero : hammingDist (vtx 3 (src t).val) (vtx 3 t.val) = 0 := by omega
          have hv : vtx 3 (src t).val = vtx 3 t.val := hammingDist_eq_zero.mp hzero
          have hi := congrArg idx3 hv
          simp [idx3_vtx] at hi
          exact heq hi
        omega
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  refine ⟨mkWalk, ?_⟩
  intro t₁ t₂ hne
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  have hsnd : ∀ (t : Fin 8) (d : (hypercube 3).Dart), d ∈ (mkWalk t).darts → d.snd = vtx 3 t.val := by
    intro t d hd
    dsimp [mkWalk] at hd
    split_ifs at hd with hst
    · rw [SimpleGraph.Walk.darts_copy] at hd; simp at hd
    · simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd; rw [hd]
  have h1 := hsnd t₁ d₁ hd₁
  have h2 := hsnd t₂ d₂ hd₂
  rw [heq] at h1
  have hv : vtx 3 t₁.val = vtx 3 t₂.val := h1.symm.trans h2
  have hi := congrArg idx3 hv
  simp [idx3_vtx] at hi
  exact hne hi

-- === Section 5: Verified 2-Lane Incremental Greedy + DFS Checker on Q_3 ===

/-- Strict evaluation helper for kernel reduction. -/
def frc (x : ℕ) (f : ℕ → Bool) : Bool := match x with | 0 => f 0 | n + 1 => f (n + 1)

lemma frc_eq (x : ℕ) (f : ℕ → Bool) : frc x f = f x := by
  cases x <;> rfl

/-- Sentinel mask 2^24 - 1 (all 24 dart-bits set). -/
def SENT : ℕ := 16777215

def gstep2 (mA mB used : ℕ) : ℕ :=
  bif Nat.beq (Nat.land used mA) 0 then Nat.lor used mA
  else bif Nat.beq (Nat.land used mB) 0 then Nat.lor used mB
  else SENT

def gstepMs : List ℕ → ℕ → ℕ
  | [], _ => SENT
  | m :: ms, used => bif Nat.beq (Nat.land used m) 0 then Nat.lor used m else gstepMs ms used

def gstepMsFast (ms : List ℕ) (used : ℕ) : ℕ :=
  bif Nat.beq used SENT then SENT else gstepMs ms used

def canMs (used : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms => bif Nat.beq (Nat.land used m) 0 then true else canMs used ms

def canMsFast (used : ℕ) (ms : List ℕ) : Bool :=
  bif Nat.beq used SENT then false else canMs used ms

def anyMask (used : ℕ) (k : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | m :: ms =>
    bif Nat.beq (Nat.land used m) 0 then
      bif frc (Nat.lor used m) k then true else anyMask used k ms
    else anyMask used k ms

structure UEnt where
  u : ℕ
  pw : ℕ
  fmask : ℕ
  a0 : ℕ
  b0 : ℕ
  a1 : ℕ
  b1 : ℕ
  ms : List ℕ

def tbl0 : List UEnt := [
  ⟨0, 1, 2, 0, 0, 0, 0, [0]⟩,
  ⟨1, 4, 8, 8, 656, 8, 49184, [8, 656, 49184]⟩,
  ⟨2, 16, 32, 128, 1096, 128, 540928, [128, 1096, 540928]⟩,
  ⟨3, 64, 128, 640, 1032, 1032, 640, [640, 1032, 541440, 50208, 2639872, 3147904, 4245504, 4327432]⟩,
  ⟨4, 256, 512, 16384, 135176, 16384, 1056896, [16384, 135176, 1056896]⟩,
  ⟨5, 1024, 2048, 49152, 131080, 131080, 49152, [49152, 131080, 1089664, 2703360, 3211392, 8454784, 8455176, 131728]⟩,
  ⟨6, 4096, 8192, 540672, 1048704, 1048704, 540672, [540672, 1048704, 4505600, 4587528, 8651392, 8651784, 659464, 1049672]⟩,
  ⟨7, 16384, 32768, 2637824, 3145856, 8389640, 8389248, [2637824, 3145856, 4243456, 4325384, 8389248, 8389640]⟩
]
def tbl1 : List UEnt := [
  ⟨0, 1, 2, 1, 1090, 1, 135172, [1, 1090, 135172]⟩,
  ⟨1, 4, 8, 0, 0, 0, 0, [0]⟩,
  ⟨2, 16, 32, 1088, 129, 129, 1088, [1088, 129, 4327488, 135300, 4587776, 8652032, 659712, 540929]⟩,
  ⟨3, 64, 128, 1024, 641, 1024, 4327424, [1024, 641, 4327424]⟩,
  ⟨4, 256, 512, 135168, 16385, 16385, 135168, [135168, 16385, 8459264, 4595712, 8659968, 1057856, 1056897, 17474]⟩,
  ⟨5, 1024, 2048, 131072, 49153, 131072, 8455168, [131072, 49153, 8455168]⟩,
  ⟨6, 4096, 8192, 4587520, 8651776, 1048705, 1049664, [4587520, 8651776, 659456, 540673, 1049664, 1048705]⟩,
  ⟨7, 16384, 32768, 4325376, 8389632, 8389632, 4325376, [4325376, 8389632, 2756608, 2637825, 3146816, 3145857, 4243457, 8389249]⟩
]
def tbl2 : List UEnt := [
  ⟨0, 1, 2, 2, 529, 2, 1056772, [2, 529, 1056772]⟩,
  ⟨1, 4, 8, 10, 528, 528, 10, [10, 528, 1056780, 3147792, 1089568, 49186, 3211296, 8454688]⟩,
  ⟨2, 16, 32, 0, 0, 0, 0, [0]⟩,
  ⟨3, 64, 128, 512, 1034, 512, 3147776, [512, 1034, 3147776]⟩,
  ⟨4, 256, 512, 1056768, 16386, 16386, 1056768, [1056768, 16386, 3215360, 8458752, 135178, 135696, 8659456, 16913]⟩,
  ⟨5, 1024, 2048, 1089536, 49154, 131600, 131082, [1089536, 49154, 3211264, 8454656, 131082, 131600]⟩,
  ⟨6, 4096, 8192, 1048576, 8651264, 1048576, 540674, [1048576, 8651264, 540674]⟩,
  ⟨7, 16384, 32768, 3145728, 8389120, 8389120, 3145728, [3145728, 8389120, 2637826, 5283840, 4243458, 4325386, 4325904, 8389642]⟩
]
def tbl3 : List UEnt := [
  ⟨0, 1, 2, 17, 66, 66, 17, [17, 66, 8454177, 8651010, 8458244, 135188, 8658948, 1056836]⟩,
  ⟨1, 4, 8, 16, 74, 16, 8454176, [16, 74, 8454176]⟩,
  ⟨2, 16, 32, 64, 145, 64, 8651008, [64, 145, 8651008]⟩,
  ⟨3, 64, 128, 0, 0, 0, 0, [0]⟩,
  ⟨4, 256, 512, 8458240, 135184, 16450, 16401, [8458240, 135184, 8658944, 1056832, 16401, 16450]⟩,
  ⟨5, 1024, 2048, 8454144, 131088, 131088, 8454144, [8454144, 131088, 8691712, 1089600, 49169, 49218, 3211328, 131146]⟩,
  ⟨6, 4096, 8192, 8650752, 1048640, 1048640, 8650752, [8650752, 1048640, 4587536, 8982528, 659472, 540689, 540738, 1048721]⟩,
  ⟨7, 16384, 32768, 8388608, 3145792, 8388608, 4325392, [8388608, 3145792, 4325392]⟩
]
def tbl4 : List UEnt := [
  ⟨0, 1, 2, 4, 32801, 4, 524546, [4, 32801, 524546]⟩,
  ⟨1, 4, 8, 12, 32800, 32800, 12, [12, 32800, 524554, 660, 525072, 2623504, 4229136, 2687008]⟩,
  ⟨2, 16, 32, 132, 524544, 524544, 132, [132, 524544, 1100, 33888, 2623552, 4229184, 32929, 4489472]⟩,
  ⟨3, 64, 128, 644, 525056, 4229120, 2623488, [644, 525056, 1036, 33824, 2623488, 4229120]⟩,
  ⟨4, 256, 512, 0, 0, 0, 0, [0]⟩,
  ⟨5, 1024, 2048, 32768, 2686976, 32768, 131084, [32768, 2686976, 131084]⟩,
  ⟨6, 4096, 8192, 524288, 4489216, 524288, 1048708, [524288, 4489216, 1048708]⟩,
  ⟨7, 16384, 32768, 2621440, 4227072, 4227072, 2621440, [2621440, 4227072, 3145860, 4325388, 8389252, 8913664, 8389644, 8422432]⟩
]
def tbl5 : List UEnt := [
  ⟨0, 1, 2, 33, 4100, 4100, 33, [33, 4100, 4196369, 1122, 4196418, 4456706, 528642, 4464644]⟩,
  ⟨1, 4, 8, 32, 4108, 32, 4196368, [32, 4108, 4196368]⟩,
  ⟨2, 16, 32, 1120, 4196416, 528640, 4456704, [1120, 4196416, 161, 4228, 4456704, 528640]⟩,
  ⟨3, 64, 128, 1056, 4196352, 4196352, 1056, [1056, 4196352, 673, 4740, 4457216, 529152, 5132, 2627584]⟩,
  ⟨4, 256, 512, 4096, 4464640, 4096, 16417, [4096, 4464640, 16417]⟩,
  ⟨5, 1024, 2048, 0, 0, 0, 0, [0]⟩,
  ⟨6, 4096, 8192, 4456448, 528384, 528384, 4456448, [4456448, 528384, 8651808, 540705, 1049696, 5244992, 1048737, 1052804]⟩,
  ⟨7, 16384, 32768, 4194304, 2625536, 4194304, 8389664, [4194304, 2625536, 8389664]⟩
]
def tbl6 : List UEnt := [
  ⟨0, 1, 2, 258, 8196, 8196, 258, [258, 8196, 785, 2099217, 40993, 2162721, 2099266, 2166788]⟩,
  ⟨1, 4, 8, 266, 8204, 2162720, 40992, [266, 8204, 784, 2099216, 40992, 2162720]⟩,
  ⟨2, 16, 32, 256, 2099264, 256, 8324, [256, 2099264, 8324]⟩,
  ⟨3, 64, 128, 768, 2099200, 2099200, 768, [768, 2099200, 8836, 1290, 9228, 42016, 2163744, 4237312]⟩,
  ⟨4, 256, 512, 8192, 2166784, 8192, 16642, [8192, 2166784, 16642]⟩,
  ⟨5, 1024, 2048, 40960, 2162688, 2162688, 40960, [40960, 2162688, 49410, 8454912, 131338, 139276, 131856, 2230288]⟩,
  ⟨6, 4096, 8192, 0, 0, 0, 0, [0]⟩,
  ⟨7, 16384, 32768, 2097152, 4235264, 2097152, 8389376, [2097152, 4235264, 8389376]⟩
]
def tbl7 : List UEnt := [
  ⟨0, 1, 2, 2065, 65569, 270340, 69636, [2065, 65569, 2114, 262402, 69636, 270340]⟩,
  ⟨1, 4, 8, 2064, 65568, 65568, 2064, [2064, 65568, 2122, 262410, 69644, 270348, 262928, 303136]⟩,
  ⟨2, 16, 32, 2112, 262400, 262400, 2112, [2112, 262400, 66656, 2193, 65697, 69764, 270468, 594176]⟩,
  ⟨3, 64, 128, 2048, 262912, 2048, 66592, [2048, 262912, 66592]⟩,
  ⟨4, 256, 512, 69632, 270336, 270336, 69632, [69632, 270336, 137232, 1058880, 18449, 81953, 18498, 278786]⟩,
  ⟨5, 1024, 2048, 65536, 303104, 65536, 133136, [65536, 303104, 133136]⟩,
  ⟨6, 4096, 8192, 262144, 593920, 262144, 1050688, [262144, 593920, 1050688]⟩,
  ⟨7, 16384, 32768, 0, 0, 0, 0, [0]⟩
]

def eachU (f : UEnt → Bool) : List UEnt → Bool
  | [] => true
  | e :: es => bif f e then eachU f es else false

lemma eachU_mem {f : UEnt → Bool} {l : List UEnt} (h : eachU f l = true) :
    ∀ e ∈ l, f e = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    unfold eachU at h
    cases ha : f a
    · simp [ha] at h
    · rw [ha, cond_true] at h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact ih h e he

def dfsRoute : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | ms :: rest, used => anyMask used (fun used' => dfsRoute rest used') ms

/-- Dart bit index in 0..23: 3 * u + dir where v = u ^^^ (1 <<< dir). -/
def dartBit (d : (hypercube 3).Dart) : ℕ :=
  let u := (idx3 d.fst).val
  let v := (idx3 d.snd).val
  let x := Nat.xor u v
  let dir := if x = 1 then 0 else if x = 2 then 1 else 2
  3 * u + dir

/-- A 24-bit mask m is valid for (s, t) if it contains all dart-bits of some walk s → t in Q_3. -/
def ValidMask (s t : Fin 8) (m : ℕ) : Prop :=
  ∃ w : (hypercube 3).Walk (vtx 3 s.val) (vtx 3 t.val),
    ∀ d ∈ w.darts, m.testBit (dartBit d) = true

/-- Executable verifier that mask m contains a walk of length ≤ fuel from u to t. -/
def hasPathInMask : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, u, t, _ => Nat.beq u t
  | fuel + 1, u, t, m =>
    bif Nat.beq u t then true else
    (m.testBit (3 * u) && hasPathInMask fuel (Nat.xor u 1) t m) ||
    (m.testBit (3 * u + 1) && hasPathInMask fuel (Nat.xor u 2) t m) ||
    (m.testBit (3 * u + 2) && hasPathInMask fuel (Nat.xor u 4) t m)

lemma flip_lt8 (u : Fin 8) (dir : Fin 3) : Nat.xor u.val (2 ^ dir.val) < 8 := by
  fin_cases u <;> fin_cases dir <;> decide

lemma vtx_flip_adj (u : Fin 8) (dir : Fin 3) :
    (hypercube 3).Adj (vtx 3 u.val) (vtx 3 (Nat.xor u.val (2 ^ dir.val))) := by
  change hammingDist (vtx 3 u.val) (vtx 3 (Nat.xor u.val (2 ^ dir.val))) = 1
  fin_cases u <;> fin_cases dir <;> decide

lemma dartBit_flip (u : Fin 8) (dir : Fin 3) :
    dartBit ⟨(vtx 3 u.val, vtx 3 (Nat.xor u.val (2 ^ dir.val))), vtx_flip_adj u dir⟩ =
      3 * u.val + dir.val := by
  fin_cases u <;> fin_cases dir <;> decide

lemma validMask_of_hasPathInMask :
    ∀ (fuel : ℕ) (u t : Fin 8) (m : ℕ),
      hasPathInMask fuel u.val t.val m = true → ValidMask u t m
  | 0, u, t, m, h => by
    unfold hasPathInMask at h
    have heq : u = t := Fin.ext (Nat.eq_of_beq_eq_true h)
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | fuel + 1, u, t, m, h => by
    unfold hasPathInMask at h
    cases hut : Nat.beq u.val t.val
    · rw [hut, cond_false] at h
      have step : ∀ (dir : Fin 3),
          m.testBit (3 * u.val + dir.val) = true →
          hasPathInMask fuel (Nat.xor u.val (2 ^ dir.val)) t.val m = true →
          ValidMask u t m := by
        intro dir hbit hrec
        let u' : Fin 8 := ⟨Nat.xor u.val (2 ^ dir.val), flip_lt8 u dir⟩
        obtain ⟨w, hw⟩ := validMask_of_hasPathInMask fuel u' t m hrec
        refine ⟨SimpleGraph.Walk.cons (vtx_flip_adj u dir) w, ?_⟩
        intro d hd
        simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · rw [dartBit_flip u dir]; exact hbit
        · exact hw d hd
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (⟨h0, h0'⟩ | ⟨h1, h1'⟩) | ⟨h2, h2'⟩
      · exact step ⟨0, by decide⟩ h0 h0'
      · exact step ⟨1, by decide⟩ h1 h1'
      · exact step ⟨2, by decide⟩ h2 h2'
    · have heq : u = t := Fin.ext (Nat.eq_of_beq_eq_true hut)
      subst heq
      exact ⟨SimpleGraph.Walk.nil, by simp⟩

/-- Lookup table by target t : Fin 8. -/
def tblOf : Fin 8 → List UEnt
  | ⟨0, _⟩ => tbl0
  | ⟨1, _⟩ => tbl1
  | ⟨2, _⟩ => tbl2
  | ⟨3, _⟩ => tbl3
  | ⟨4, _⟩ => tbl4
  | ⟨5, _⟩ => tbl5
  | ⟨6, _⟩ => tbl6
  | ⟨7, _⟩ => tbl7

def defaultUEnt : UEnt := ⟨0, 0, 0, 0, 0, 0, 0, []⟩

def entOf (t s : Fin 8) : UEnt := (tblOf t).getD s.val defaultUEnt

def checkEnt (t s : ℕ) (e : UEnt) : Bool :=
  Nat.beq e.u s &&
  Nat.beq e.pw (4 ^ s) &&
  Nat.beq e.fmask (2 * 4 ^ s) &&
  Nat.blt e.a0 16777216 &&
  Nat.blt e.b0 16777216 &&
  Nat.blt e.a1 16777216 &&
  Nat.blt e.b1 16777216 &&
  hasPathInMask 5 s t e.a0 &&
  hasPathInMask 5 s t e.b0 &&
  hasPathInMask 5 s t e.a1 &&
  hasPathInMask 5 s t e.b1 &&
  allList (fun m => Nat.blt m 16777216 && hasPathInMask 5 s t m) e.ms

theorem tbls_valid :
    ∀ t s : Fin 8,
      (tblOf t).length = 8 ∧
      checkEnt t.val s.val (entOf t s) = true := by
  decide +kernel

lemma entOf_props (t s : Fin 8) :
    entOf t s ∈ tblOf t ∧
    (entOf t s).u = s.val ∧
    (entOf t s).pw = 4 ^ s.val ∧
    (entOf t s).fmask = 2 * 4 ^ s.val ∧
    (entOf t s).a0 < 16777216 ∧
    (entOf t s).b0 < 16777216 ∧
    (entOf t s).a1 < 16777216 ∧
    (entOf t s).b1 < 16777216 ∧
    ValidMask s t (entOf t s).a0 ∧
    ValidMask s t (entOf t s).b0 ∧
    ValidMask s t (entOf t s).a1 ∧
    ValidMask s t (entOf t s).b1 ∧
    (∀ m ∈ (entOf t s).ms, ValidMask s t m) := by
  have ⟨hlen, hchk⟩ := tbls_valid t s
  unfold checkEnt at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hpw⟩, hfm⟩, ha0l⟩, hb0l⟩, ha1l⟩, hb1l⟩, ha0⟩, hb0⟩, ha1⟩, hb1⟩, hms⟩
  refine ⟨?_, Nat.eq_of_beq_eq_true hu, Nat.eq_of_beq_eq_true hpw, Nat.eq_of_beq_eq_true hfm,
    Nat.blt_eq.mp ha0l, Nat.blt_eq.mp hb0l, Nat.blt_eq.mp ha1l, Nat.blt_eq.mp hb1l,
    validMask_of_hasPathInMask 5 s t _ ha0, validMask_of_hasPathInMask 5 s t _ hb0,
    validMask_of_hasPathInMask 5 s t _ ha1, validMask_of_hasPathInMask 5 s t _ hb1, ?_⟩
  · unfold entOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  · intro m hm
    have hm' := allList_mem hms m hm
    simp only [Bool.and_eq_true] at hm'
    exact validMask_of_hasPathInMask 5 s t m hm'.2

lemma nat_land_testBit (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma nat_lor_testBit (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

/-- Disjointness of two walks whose dart-bits lie in bit-disjoint masks. -/
lemma walks_disjoint_of_land_zero {u₁ v₁ u₂ v₂ : Fin 3 → Bool}
    {w₁ : (hypercube 3).Walk u₁ v₁} {w₂ : (hypercube 3).Walk u₂ v₂} {m₁ m₂ : ℕ}
    (h₁ : ∀ d ∈ w₁.darts, m₁.testBit (dartBit d) = true)
    (h₂ : ∀ d ∈ w₂.darts, m₂.testBit (dartBit d) = true)
    (hdisj : Nat.land m₁ m₂ = 0) :
    w₁.darts.Disjoint w₂.darts := by
  rw [List.disjoint_iff_ne]
  intro d₁ hd₁ d₂ hd₂ heq
  subst heq
  have hb1 := h₁ d₁ hd₁
  have hb2 := h₂ d₁ hd₂
  have h0 : (Nat.land m₁ m₂).testBit (dartBit d₁) = false := by rw [hdisj]; simp
  rw [nat_land_testBit, hb1, hb2] at h0
  simp at h0

/-- Invariant for incremental greedy routing: if used ≠ SENT, all pairs in the list have
    pairwise dart-disjoint walks whose dart-bits are set in used. -/
def Covers (used : ℕ) (pairs : List (Fin 8 × Fin 8)) : Prop :=
  used ≠ SENT →
    ∃ ws : ∀ i : Fin pairs.length,
        (hypercube 3).Walk (vtx 3 (pairs[i]).1.val) (vtx 3 (pairs[i]).2.val),
      (∀ i j, i ≠ j → (ws i).darts.Disjoint (ws j).darts) ∧
      (∀ i d, d ∈ (ws i).darts → used.testBit (dartBit d) = true)

lemma land_sent {m : ℕ} (hm : m < 16777216) : Nat.land SENT m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [nat_land_testBit]
  by_cases hi : i < 24
  · have hsent : SENT.testBit i = true := by
      have : SENT = 2 ^ 24 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    rw [hsent, Bool.true_and]
  · have hzero : m.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 24 ≤ i)))
    rw [hzero, Bool.and_false]

lemma covers_singleton {s t : Fin 8} {m : ℕ} (hv : ValidMask s t m) :
    Covers m [(s, t)] := by
  intro _
  obtain ⟨w, hw⟩ := hv
  refine ⟨fun ⟨i, hi⟩ => match i, hi with | 0, _ => w, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; exact absurd rfl hij
  · intro ⟨i, hi⟩ d hd
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hw d hd

lemma walks_cons_of_covers {used m : ℕ} {s t : Fin 8} {pairs : List (Fin 8 × Fin 8)}
    (hcov : Covers used pairs) (hne : used ≠ SENT)
    (hdisj : Nat.land used m = 0) (hv : ValidMask s t m) :
    ∃ ws : ∀ i : Fin ((s, t) :: pairs).length,
        (hypercube 3).Walk (vtx 3 (((s, t) :: pairs)[i]).1.val)
          (vtx 3 (((s, t) :: pairs)[i]).2.val),
      (∀ i j, i ≠ j → (ws i).darts.Disjoint (ws j).darts) ∧
      (∀ i d, d ∈ (ws i).darts → (Nat.lor used m).testBit (dartBit d) = true) := by
  obtain ⟨ws, hws_disj, hws_bit⟩ := hcov hne
  obtain ⟨w, hw⟩ := hv
  let ws' : ∀ i : Fin ((s, t) :: pairs).length,
      (hypercube 3).Walk (vtx 3 (((s, t) :: pairs)[i]).1.val)
        (vtx 3 (((s, t) :: pairs)[i]).2.val) :=
    fun i => Fin.cases w ws i
  refine ⟨ws', ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, j' + 1 =>
      exact (walks_disjoint_of_land_zero (hws_bit ⟨j', Nat.lt_of_succ_lt_succ hj⟩) hw hdisj).symm
    | i' + 1, 0 =>
      exact walks_disjoint_of_land_zero (hws_bit ⟨i', Nat.lt_of_succ_lt_succ hi⟩) hw hdisj
    | i' + 1, j' + 1 =>
      exact hws_disj ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        (fun h => hij (Fin.ext (congrArg (fun x => x.val + 1) h)))
  · intro ⟨i, hi⟩ d hd
    rw [nat_lor_testBit]
    match i with
    | 0 =>
      rw [hw d hd, Bool.or_true]
    | i' + 1 =>
      rw [hws_bit ⟨i', Nat.lt_of_succ_lt_succ hi⟩ d hd, Bool.true_or]

lemma covers_cons {used m : ℕ} {s t : Fin 8} {pairs : List (Fin 8 × Fin 8)}
    (hcov : Covers used pairs) (hne : used ≠ SENT)
    (hdisj : Nat.land used m = 0) (hv : ValidMask s t m) :
    Covers (Nat.lor used m) ((s, t) :: pairs) :=
  fun _ => walks_cons_of_covers hcov hne hdisj hv

lemma covers_gstep2 {used mA mB : ℕ} {s t : Fin 8} {pairs : List (Fin 8 × Fin 8)}
    (hcov : Covers used pairs)
    (hAlt : mA < 16777216) (hBlt : mB < 16777216)
    (hvA : ValidMask s t mA) (hvB : ValidMask s t mB) :
    Covers (gstep2 mA mB used) ((s, t) :: pairs) := by
  intro hne
  have hused : used ≠ SENT := by
    intro hus
    subst hus
    unfold gstep2 at hne
    rw [land_sent hAlt, land_sent hBlt] at hne
    cases hA0 : Nat.beq mA 0
    · rw [hA0, cond_false] at hne
      cases hB0 : Nat.beq mB 0
      · rw [hB0, cond_false] at hne; exact hne rfl
      · rw [hB0, cond_true, Nat.eq_of_beq_eq_true hB0] at hne
        exact hne (Nat.or_zero SENT)
    · rw [hA0, cond_true, Nat.eq_of_beq_eq_true hA0] at hne
      exact hne (Nat.or_zero SENT)
  unfold gstep2 at hne ⊢
  cases hA0 : Nat.beq (Nat.land used mA) 0
  · simp only [hA0, cond_false] at hne ⊢
    cases hB0 : Nat.beq (Nat.land used mB) 0
    · simp only [hB0, cond_false] at hne; exact absurd rfl hne
    · simp only [hB0, cond_true] at hne ⊢
      exact covers_cons hcov hused (Nat.eq_of_beq_eq_true hB0) hvB hne
  · simp only [hA0, cond_true] at hne ⊢
    exact covers_cons hcov hused (Nat.eq_of_beq_eq_true hA0) hvA hne

lemma covers_gstepMsFast {used : ℕ} {ms : List ℕ} {s t : Fin 8} {pairs : List (Fin 8 × Fin 8)}
    (hcov : Covers used pairs) (hv : ∀ m ∈ ms, ValidMask s t m) :
    Covers (gstepMsFast ms used) ((s, t) :: pairs) := by
  intro hne
  unfold gstepMsFast at hne ⊢
  cases hus : Nat.beq used SENT
  · simp only [hus, cond_false] at hne ⊢
    have hused : used ≠ SENT := fun h => by rw [h, Nat.beq_refl] at hus; exact Bool.noConfusion hus
    induction ms with
    | nil => simp [gstepMs] at hne
    | cons m rest ih =>
      unfold gstepMs at hne ⊢
      cases h0 : Nat.beq (Nat.land used m) 0
      · simp only [h0, cond_false] at hne ⊢
        exact ih (fun x hx => hv x (List.mem_cons_of_mem m hx)) hne
      · simp only [h0, cond_true] at hne ⊢
        exact covers_cons hcov hused (Nat.eq_of_beq_eq_true h0) (hv m List.mem_cons_self) hne
  · simp only [hus, cond_true] at hne
    exact absurd rfl hne

lemma canMsFast_sound {used : ℕ} {ms : List ℕ} (hok : canMsFast used ms = true) :
    used ≠ SENT ∧ ∃ m ∈ ms, Nat.land used m = 0 := by
  unfold canMsFast at hok
  cases hus : Nat.beq used SENT
  · simp only [hus, cond_false] at hok
    have hne : used ≠ SENT := fun h => by rw [h, Nat.beq_refl] at hus; exact Bool.noConfusion hus
    refine ⟨hne, ?_⟩
    induction ms with
    | nil => simp [canMs] at hok
    | cons m rest ih =>
      unfold canMs at hok
      cases h0 : Nat.beq (Nat.land used m) 0
      · simp only [h0, cond_false] at hok
        obtain ⟨m', hm', hd'⟩ := ih hok
        exact ⟨m', List.mem_cons_of_mem m hm', hd'⟩
      · exact ⟨m, List.mem_cons_self, Nat.eq_of_beq_eq_true h0⟩
  · simp only [hus, cond_true] at hok
    exact Bool.noConfusion hok

/-- Soundness of dfsRoute. -/
lemma dfsRoute_sound :
    ∀ (msl : List (List ℕ)) (pairs : List (Fin 8 × Fin 8)) (used : ℕ),
      (hlen : msl.length = pairs.length) →
      (∀ i : Fin pairs.length, ∀ m ∈ msl[i.val]'(by have := i.isLt; omega), ValidMask (pairs[i]).1 (pairs[i]).2 m) →
      dfsRoute msl used = true →
      ∃ ws : ∀ i : Fin pairs.length,
          (hypercube 3).Walk (vtx 3 (pairs[i]).1.val) (vtx 3 (pairs[i]).2.val),
        (∀ i j, i ≠ j → (ws i).darts.Disjoint (ws j).darts) ∧
        (∀ i d, d ∈ (ws i).darts → used.testBit (dartBit d) = false)
  | [], [], _, _, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | ms :: rest, (s, t) :: pairs, used, hlen, hval, hdfs => by
    unfold dfsRoute at hdfs
    have hany : ∀ (l : List ℕ),
        (∀ m ∈ l, ValidMask s t m) →
        anyMask used (fun used' => dfsRoute rest used') l = true →
        ∃ m ∈ l, Nat.land used m = 0 ∧ dfsRoute rest (Nat.lor used m) = true := by
      intro l hl ha
      induction l with
      | nil => simp [anyMask] at ha
      | cons m l' ih =>
        unfold anyMask at ha
        cases hdisj : Nat.beq (Nat.land used m) 0
        · rw [hdisj, cond_false] at ha
          obtain ⟨m', hm', hd', hr'⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem m hx)) ha
          exact ⟨m', List.mem_cons_of_mem m hm', hd', hr'⟩
        · rw [hdisj, cond_true, frc_eq] at ha
          cases hrec : dfsRoute rest (Nat.lor used m)
          · rw [hrec, cond_false] at ha
            obtain ⟨m', hm', hd', hr'⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem m hx)) ha
            exact ⟨m', List.mem_cons_of_mem m hm', hd', hr'⟩
          · exact ⟨m, List.mem_cons_self, Nat.eq_of_beq_eq_true hdisj, hrec⟩
    have hms_val : ∀ m ∈ ms, ValidMask s t m := fun m hm =>
      hval ⟨0, Nat.zero_lt_succ _⟩ m hm
    obtain ⟨m, hm, hdisj, hrec⟩ := hany ms hms_val hdfs
    have hval_rest : ∀ i : Fin pairs.length, ∀ m' ∈ rest[i.val]'(by simp at hlen; have := i.isLt; omega),
        ValidMask (pairs[i]).1 (pairs[i]).2 m' := fun i m' hm' =>
      hval i.succ m' hm'
    obtain ⟨ws, hws_disj, hws_free⟩ :=
      dfsRoute_sound rest pairs (Nat.lor used m) (by simp at hlen; omega) hval_rest hrec
    obtain ⟨w, hw⟩ := hms_val m hm
    have hw_free : ∀ d ∈ w.darts, used.testBit (dartBit d) = false := by
      intro d hd
      have h0 : (Nat.land used m).testBit (dartBit d) = false := by rw [hdisj]; simp
      rw [nat_land_testBit, hw d hd, Bool.and_true] at h0
      exact h0
    let ws' : ∀ i : Fin ((s, t) :: pairs).length,
        (hypercube 3).Walk (vtx 3 (((s, t) :: pairs)[i]).1.val)
          (vtx 3 (((s, t) :: pairs)[i]).2.val) :=
      fun i => Fin.cases w ws i
    refine ⟨ws', ?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      match i, j with
      | 0, 0 => exact absurd rfl hij
      | 0, j' + 1 =>
        rw [List.disjoint_iff_ne]
        intro d₁ hd₁ d₂ hd₂ heq; subst heq
        have hf := hws_free ⟨j', Nat.lt_of_succ_lt_succ hj⟩ d₁ hd₂
        rw [nat_lor_testBit, hw d₁ hd₁, Bool.or_true] at hf
        simp at hf
      | i' + 1, 0 =>
        rw [List.disjoint_iff_ne]
        intro d₁ hd₁ d₂ hd₂ heq; subst heq
        have hf := hws_free ⟨i', Nat.lt_of_succ_lt_succ hi⟩ d₁ hd₁
        rw [nat_lor_testBit, hw d₁ hd₂, Bool.or_true] at hf
        simp at hf
      | i' + 1, j' + 1 =>
        exact hws_disj ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
          (fun h => hij (Fin.ext (congrArg (fun x => x.val + 1) h)))
    · intro ⟨i, hi⟩ d hd
      match i with
      | 0 => exact hw_free d hd
      | i' + 1 =>
        have hf := hws_free ⟨i', Nat.lt_of_succ_lt_succ hi⟩ d hd
        rw [nat_lor_testBit, Bool.or_eq_false_iff] at hf
        exact hf.1

/-- Convert pairwise dart-disjoint walks for any list of pairs covering all (src t, t) into Routable21 src. -/
lemma routable21_of_pairs_walks (src : Fin 8 → Fin 8) (pairs : List (Fin 8 × Fin 8))
    (hmem : ∀ t : Fin 8, (src t, t) ∈ pairs)
    (ws : ∀ i : Fin pairs.length,
        (hypercube 3).Walk (vtx 3 (pairs[i]).1.val) (vtx 3 (pairs[i]).2.val))
    (hdisj : ∀ i j, i ≠ j → (ws i).darts.Disjoint (ws j).darts) :
    Routable21 src := by
  have hex : ∀ t : Fin 8, ∃ i : Fin pairs.length, pairs[i] = (src t, t) := by
    intro t
    obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp (hmem t)
    exact ⟨⟨k, hk⟩, htk⟩
  let idx : Fin 8 → Fin pairs.length := fun t => (hex t).choose
  have hidx : ∀ t : Fin 8, pairs[idx t] = (src t, t) := fun t => (hex t).choose_spec
  refine ⟨fun t => (ws (idx t)).copy
    (congrArg (fun p => vtx 3 p.1.val) (hidx t))
    (congrArg (fun p => vtx 3 p.2.val) (hidx t)), ?_⟩
  intro t₁ t₂ hne
  rw [SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_copy]
  apply hdisj
  intro heq
  apply hne
  have h1 := congrArg Prod.snd (hidx t₁)
  have h2 := congrArg Prod.snd (hidx t₂)
  simp only [heq] at h1
  exact h1.symm.trans h2

/-- Multiplicity counter encoding: sum of 4^(src t) over a prefix of targets. -/
def encCnt (l : List (Fin 8)) : ℕ :=
  l.foldl (fun acc u => acc + 4 ^ u.val) 0

lemma encCnt_eq_sum (l : List (Fin 8)) :
    encCnt l = ∑ u : Fin 8, l.count u * 4 ^ u.val := by
  unfold encCnt
  have hgen : ∀ (acc : ℕ) (l : List (Fin 8)),
      l.foldl (fun a u => a + 4 ^ u.val) acc = acc + ∑ u : Fin 8, l.count u * 4 ^ u.val := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih]
      have hsum : (∑ u : Fin 8, (x :: xs).count u * 4 ^ u.val) =
          4 ^ x.val + ∑ u : Fin 8, xs.count u * 4 ^ u.val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hrest : ∑ u ∈ Finset.univ.erase x, (x :: xs).count u * 4 ^ u.val =
            ∑ u ∈ Finset.univ.erase x, xs.count u * 4 ^ u.val := by
          apply Finset.sum_congr rfl
          intro u hu
          have hux : u ≠ x := Finset.ne_of_mem_erase hu
          simp [hux.symm]
        rw [hrest]
        simp [Nat.add_mul]
        omega
      omega
  rw [hgen, Nat.zero_add]

lemma encCnt_testBit_odd (l : List (Fin 8)) (hcnt : ∀ u : Fin 8, l.count u ≤ 2) (v : Fin 8) :
    (encCnt l).testBit (2 * v.val + 1) = decide (l.count v = 2) := by
  rw [encCnt_eq_sum]
  have hdiv : (∑ u : Fin 8, l.count u * 4 ^ u.val) / 2 ^ (2 * v.val + 1) % 2 =
      if l.count v = 2 then 1 else 0 := by
    have hlo : (∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), l.count u * 4 ^ u.val) <
        2 ^ (2 * v.val) := by
      have hbound : ∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), l.count u * 4 ^ u.val ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), 3 * 4 ^ u.val := by
        apply Finset.sum_le_sum
        intro u _
        have := hcnt u
        exact Nat.mul_le_mul_right _ (by omega)
      have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, 3 * 4 ^ k) + 1 = 4 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ]; ring_nf at ih ⊢; omega
      have hmap : ∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), 3 * 4 ^ u.val =
          ∑ k ∈ Finset.range v.val, 3 * 4 ^ k := by
        apply Finset.sum_bij (fun u _ => u.val)
        · intro u hu; simp at hu ⊢; exact hu
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro k hk; simp at hk; have hv8 := v.isLt; exact ⟨⟨k, by omega⟩, by simp; exact hk, rfl⟩
        · intro u _; rfl
      have hg := hgeom v.val
      have h4 : 4 ^ v.val = 2 ^ (2 * v.val) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
      omega
    have hhi : ∃ Q : ℕ, (∑ u ∈ Finset.univ.filter (fun u : Fin 8 => v.val < u.val), l.count u * 4 ^ u.val) =
        Q * 2 ^ (2 * v.val + 2) := by
      have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin 8 => v.val < u.val),
          2 ^ (2 * v.val + 2) ∣ l.count u * 4 ^ u.val := by
        intro u hu
        simp at hu
        apply dvd_mul_of_dvd_right
        rw [show (4 : ℕ) ^ u.val = 2 ^ (2 * u.val) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]]
        exact Nat.pow_dvd_pow 2 (by omega)
      exact (Finset.dvd_sum hterm).imp fun Q hQ => by rw [hQ, mul_comm]
    obtain ⟨Q, hQ⟩ := hhi
    have hsplit : (∑ u : Fin 8, l.count u * 4 ^ u.val) =
        (∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), l.count u * 4 ^ u.val) +
        l.count v * 4 ^ v.val +
        (∑ u ∈ Finset.univ.filter (fun u : Fin 8 => v.val < u.val), l.count u * 4 ^ u.val) := by
      have h1 : (Finset.univ : Finset (Fin 8)) =
          (Finset.univ.filter (fun u : Fin 8 => u.val < v.val)) ∪
          ({v} ∪ Finset.univ.filter (fun u : Fin 8 => v.val < u.val)) := by
        ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy u.val v.val with h | h | h
        · left; exact h
        · right; left; exact Fin.ext h
        · right; right; exact h
      conv_lhs => rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro u hu1 hu2; simp at hu1 hu2; rcases hu2 with rfl | hu2 <;> omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro u hu1 hu2; simp at hu1 hu2; subst hu1; omega),
        Finset.sum_singleton]
      omega

    rw [hsplit, hQ]
    have h4 : 4 ^ v.val = 2 ^ (2 * v.val) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]
    rw [h4]
    set P := 2 ^ (2 * v.val)
    have hP : 0 < P := Nat.two_pow_pos _
    have h2P : 2 ^ (2 * v.val + 1) = 2 * P := by rw [Nat.pow_succ, mul_comm]
    have h4P : 2 ^ (2 * v.val + 2) = 4 * P := by rw [Nat.pow_succ, h2P]; ring
    rw [h2P, h4P]
    set R := ∑ u ∈ Finset.univ.filter (fun u : Fin 8 => u.val < v.val), l.count u * 4 ^ u.val
    have hcv : l.count v ≤ 2 := hcnt v
    have hle : R < P := hlo
    have h2Ppos : 0 < 2 * P := Nat.mul_pos (by norm_num) hP
    have hRlt2P : R < 2 * P := by omega
    have hRPlt2P : R + P < 2 * P := by omega
    rcases (show l.count v = 0 ∨ l.count v = 1 ∨ l.count v = 2 by omega) with hc | hc | hc
    · rw [hc]; simp only [zero_mul, add_zero, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hrew : R + Q * (4 * P) = R + (2 * Q) * (2 * P) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ h2Ppos, Nat.div_eq_of_lt hRlt2P, Nat.zero_add]
      exact Nat.mul_mod_right 2 Q
    · rw [hc]; simp only [one_mul, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hrew : R + P + Q * (4 * P) = (R + P) + (2 * Q) * (2 * P) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ h2Ppos, Nat.div_eq_of_lt hRPlt2P, Nat.zero_add]
      exact Nat.mul_mod_right 2 Q
    · rw [hc]; simp only [↓reduceIte]
      have hrew : R + 2 * P + Q * (4 * P) = R + (2 * Q + 1) * (2 * P) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ h2Ppos, Nat.div_eq_of_lt hRlt2P, Nat.zero_add]
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  by_cases h : l.count v = 2 <;> simp [h]

lemma land_fmask_eq_zero (l : List (Fin 8)) (v : Fin 8) (hcnt : ∀ u : Fin 8, l.count u ≤ 2)
    (hlt : l.count v < 2) :
    Nat.land (encCnt l) (2 * 4 ^ v.val) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [nat_land_testBit, Nat.zero_testBit]
  have h2 : 2 * 4 ^ v.val = 2 ^ (2 * v.val + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul, Nat.pow_succ, mul_comm]
  rw [h2, Nat.testBit_two_pow]
  by_cases hi : 2 * v.val + 1 = i
  · subst hi
    rw [encCnt_testBit_odd l hcnt v]
    simp [Nat.ne_of_lt hlt]
  · simp [hi]

lemma count_map_eq_filter_length (src : Fin 8 → Fin 8) (u : Fin 8) :
    ∀ s : List (Fin 8), (s.map src).count u = (s.filter (fun y => decide (src y = u))).length
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.count_cons, List.filter_cons, count_map_eq_filter_length src u l]
    by_cases ha : src a = u <;> simp [ha]

lemma count_map_le_filter_card (src : Fin 8 → Fin 8) (u : Fin 8)
    (s : List (Fin 8)) (hs : s.Nodup) :
    (s.map src).count u ≤ (Finset.univ.filter (fun y : Fin 8 => src y = u)).card := by
  have hsub : (s.filter (fun y => decide (src y = u))).toFinset ⊆
      Finset.univ.filter (fun y : Fin 8 => src y = u) := by
    intro y hy; simp at hy ⊢; exact hy.2
  rw [count_map_eq_filter_length, ← List.toFinset_card_of_nodup (hs.filter _)]
  exact Finset.card_le_card hsub

lemma count_prefix_lt_two {src : Fin 8 → Fin 8} (h21 : Is21 src)
    (pref : List (Fin 8)) (t : Fin 8) (hnodup : pref.Nodup) (hnot : t ∉ pref) :
    (pref.map src).count (src t) < 2 ∧ ∀ u : Fin 8, (pref.map src).count u ≤ 2 := by
  have hle : ∀ (s : List (Fin 8)), s.Nodup → ∀ u : Fin 8, (s.map src).count u ≤ 2 :=
    fun s hs u => le_trans (count_map_le_filter_card src u s hs) (h21 u)
  refine ⟨?_, hle pref hnodup⟩
  have hcons := hle (t :: pref) (List.nodup_cons.mpr ⟨hnot, hnodup⟩) (src t)
  simp at hcons
  omega

-- === Section 5b: Case 4 (src 0 = 7, S_3-canonical) ===

def lexLe3 (a1 a2 a4 b1 b2 b4 : ℕ) : Bool :=
  bif Nat.blt a1 b1 then true
  else bif Nat.beq a1 b1 then
    bif Nat.blt a2 b2 then true
    else bif Nat.beq a2 b2 then Nat.ble a4 b4 else false
  else false

def isS3Min (a1 a2 a4 : ℕ) : Bool :=
  lexLe3 a1 a2 a4 (permBits a1 0 2 1) (permBits a4 0 2 1) (permBits a2 0 2 1) &&
  lexLe3 a1 a2 a4 (permBits a2 1 0 2) (permBits a1 1 0 2) (permBits a4 1 0 2) &&
  lexLe3 a1 a2 a4 (permBits a2 1 2 0) (permBits a4 1 2 0) (permBits a1 1 2 0) &&
  lexLe3 a1 a2 a4 (permBits a4 2 0 1) (permBits a1 2 0 1) (permBits a2 2 0 1) &&
  lexLe3 a1 a2 a4 (permBits a4 2 1 0) (permBits a2 2 1 0) (permBits a1 2 1 0)

def m70 : List ℕ := [2637824, 3145856, 4243456, 4325384, 8389248, 8389640]

def bad9 : List ℕ := [
  864535, 4569367, 272855, 867287,
  913783, 2390903, 4684663, 4291959, 3505527
]

theorem bad9_subset_bad72 : allList (fun r => memListNat r bad72) bad9 = true := by decide

def encReq8 (s0 s1 s2 s3 s4 s5 s6 s7 : ℕ) : ℕ :=
  s0 + s1 * 8 + s2 * 64 + s3 * 512 + s4 * 4096 + s5 * 32768 + s6 * 262144 + s7 * 2097152

def tryLane4 (m0 : ℕ) (e1 e2 e4 e3 e5 e6 e7 : UEnt) : Bool :=
  canMsFast (gstepMsFast e6.ms (gstepMsFast e5.ms (gstepMsFast e3.ms
    (gstepMsFast e4.ms (gstepMsFast e2.ms (gstepMsFast e1.ms m0)))))) e7.ms

def checkCase4Pair (e1 e2 : UEnt) : Bool :=
  let c0 := Nat.add 16384 e1.pw
  let g0_0 := gstepMsFast e1.ms 2637824
  bif !(Nat.beq (Nat.land c0 e2.fmask) 0) then true else
  frc (Nat.add c0 e2.pw) fun c2 =>
  frc (gstepMsFast e2.ms g0_0) fun g0_2 =>
  eachU (fun e4 => bif !(Nat.beq (Nat.land c2 e4.fmask) 0) || !(isS3Min e1.u e2.u e4.u) then true else
  frc (Nat.add c2 e4.pw) fun c4 =>
  frc (gstepMsFast e4.ms g0_2) fun g0_4 =>
  eachU (fun e3 => bif !(Nat.beq (Nat.land c4 e3.fmask) 0) then true else
  frc (Nat.add c4 e3.pw) fun c3 =>
  frc (gstepMsFast e3.ms g0_4) fun g0_3 =>
  eachU (fun e5 => bif !(Nat.beq (Nat.land c3 e5.fmask) 0) then true else
  frc (Nat.add c3 e5.pw) fun c5 =>
  frc (gstepMsFast e5.ms g0_3) fun g0_5 =>
  eachU (fun e6 => bif !(Nat.beq (Nat.land c5 e6.fmask) 0) then true else
  frc (Nat.add c5 e6.pw) fun c6 =>
  frc (gstepMsFast e6.ms g0_5) fun g0_6 =>
  eachU (fun e7 => bif !(Nat.beq (Nat.land c6 e7.fmask) 0) then true else
    bif canMsFast g0_6 e7.ms then true else
    bif tryLane4 8389640 e1 e2 e4 e3 e5 e6 e7 then true else
    bif tryLane4 3145856 e1 e2 e4 e3 e5 e6 e7 then true else
    bif tryLane4 4243456 e1 e2 e4 e3 e5 e6 e7 then true else
    bif tryLane4 4325384 e1 e2 e4 e3 e5 e6 e7 then true else
    bif tryLane4 8389248 e1 e2 e4 e3 e5 e6 e7 then true else
    bif dfsRoute [m70, e1.ms, e2.ms, e4.ms, e3.ms, e5.ms, e6.ms, e7.ms] 0 then true else
    memListNat (encReq8 7 e1.u e2.u e3.u e4.u e5.u e6.u e7.u) bad9
  ) tbl7) tbl6) tbl5) tbl3) tbl4

def checkCase4Slice (e1 : UEnt) : Bool := eachU (checkCase4Pair e1) tbl2

lemma routable21_of_checkCase4Slice {src : Fin 8 → Fin 8}
    (h21 : Is21 src) (hnb : encReq src ∉ bad72)
    (hs0 : src 0 = 7) (hmin : isS3Min (src 1).val (src 2).val (src 4).val = true)
    (hchk : checkCase4Slice (entOf 1 (src 1)) = true) :
    Routable21 src := by
  have p0 := entOf_props 0 7
  have p1 := entOf_props 1 (src 1)
  have p2 := entOf_props 2 (src 2)
  have p3 := entOf_props 3 (src 3)
  have p4 := entOf_props 4 (src 4)
  have p5 := entOf_props 5 (src 5)
  have p6 := entOf_props 6 (src 6)
  have p7 := entOf_props 7 (src 7)
  have hf2 : Nat.land (encCnt ([0, 1].map src)) (entOf 2 (src 2)).fmask = 0 := by
    rw [p2.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1] 2 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf4 : Nat.land (encCnt ([0, 1, 2].map src)) (entOf 4 (src 4)).fmask = 0 := by
    rw [p4.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2] 4 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf3 : Nat.land (encCnt ([0, 1, 2, 4].map src)) (entOf 3 (src 3)).fmask = 0 := by
    rw [p3.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 4] 3 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf5 : Nat.land (encCnt ([0, 1, 2, 4, 3].map src)) (entOf 5 (src 5)).fmask = 0 := by
    rw [p5.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 4, 3] 5 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf6 : Nat.land (encCnt ([0, 1, 2, 4, 3, 5].map src)) (entOf 6 (src 6)).fmask = 0 := by
    rw [p6.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 4, 3, 5] 6 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf7 : Nat.land (encCnt ([0, 1, 2, 4, 3, 5, 6].map src)) (entOf 7 (src 7)).fmask = 0 := by
    rw [p7.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 4, 3, 5, 6] 7 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hc0 : Nat.add 16384 (entOf 1 (src 1)).pw = encCnt ([0, 1].map src) := by
    simp [encCnt, hs0, p1.2.2.1]
  unfold checkCase4Slice at hchk
  have h2 := eachU_mem hchk (entOf 2 (src 2)) p2.1
  unfold checkCase4Pair at h2
  dsimp only at h2
  rw [hc0, hf2, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h2
  have hc2 : Nat.add (encCnt ([0, 1].map src)) (entOf 2 (src 2)).pw = encCnt ([0, 1, 2].map src) := by
    simp [encCnt, p2.2.2.1]
  have h4 := eachU_mem h2 (entOf 4 (src 4)) p4.1
  rw [hc2, hf4, Nat.beq_refl, Bool.not_true, p1.2.1, p2.2.1, p4.2.1, hmin, Bool.not_true, Bool.false_or, cond_false, frc_eq, frc_eq] at h4
  have hc4 : Nat.add (encCnt ([0, 1, 2].map src)) (entOf 4 (src 4)).pw = encCnt ([0, 1, 2, 4].map src) := by
    simp [encCnt, p4.2.2.1]
  have h3 := eachU_mem h4 (entOf 3 (src 3)) p3.1
  rw [hc4, hf3, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h3
  have hc3 : Nat.add (encCnt ([0, 1, 2, 4].map src)) (entOf 3 (src 3)).pw = encCnt ([0, 1, 2, 4, 3].map src) := by
    simp [encCnt, p3.2.2.1]
  have h5 := eachU_mem h3 (entOf 5 (src 5)) p5.1
  rw [hc3, hf5, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h5
  have hc5 : Nat.add (encCnt ([0, 1, 2, 4, 3].map src)) (entOf 5 (src 5)).pw = encCnt ([0, 1, 2, 4, 3, 5].map src) := by
    simp [encCnt, p5.2.2.1]
  have h6 := eachU_mem h5 (entOf 6 (src 6)) p6.1
  rw [hc5, hf6, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h6
  have hc6 : Nat.add (encCnt ([0, 1, 2, 4, 3, 5].map src)) (entOf 6 (src 6)).pw = encCnt ([0, 1, 2, 4, 3, 5, 6].map src) := by
    simp [encCnt, p6.2.2.1]
  have h7 := eachU_mem h6 (entOf 7 (src 7)) p7.1
  rw [hc6, hf7, Nat.beq_refl, Bool.not_true, cond_false] at h7
  have hmem_rev : ∀ t : Fin 8, (src t, t) ∈
      ([(src 7, (7 : Fin 8)), (src 6, 6), (src 5, 5), (src 3, 3),
        (src 4, 4), (src 2, 2), (src 1, 1), (7, 0)] : List (Fin 8 × Fin 8)) := by
    intro t; fin_cases t <;> simp [hs0]
  have finish_lane : ∀ (m0 : ℕ), m0 ∈ m70 →
      canMsFast (gstepMsFast (entOf 6 (src 6)).ms (gstepMsFast (entOf 5 (src 5)).ms
        (gstepMsFast (entOf 3 (src 3)).ms (gstepMsFast (entOf 4 (src 4)).ms
        (gstepMsFast (entOf 2 (src 2)).ms (gstepMsFast (entOf 1 (src 1)).ms m0)))))) (entOf 7 (src 7)).ms = true →
      Routable21 src := by
    intro m0 hm0 hok
    have hcov : Covers (gstepMsFast (entOf 6 (src 6)).ms (gstepMsFast (entOf 5 (src 5)).ms
        (gstepMsFast (entOf 3 (src 3)).ms (gstepMsFast (entOf 4 (src 4)).ms
        (gstepMsFast (entOf 2 (src 2)).ms (gstepMsFast (entOf 1 (src 1)).ms m0))))))
        [(src 6, 6), (src 5, 5), (src 3, 3), (src 4, 4), (src 2, 2), (src 1, 1), (7, 0)] :=
      covers_gstepMsFast (covers_gstepMsFast (covers_gstepMsFast (covers_gstepMsFast
        (covers_gstepMsFast (covers_gstepMsFast
          (covers_singleton (p0.2.2.2.2.2.2.2.2.2.2.2.2 m0 hm0))
          p1.2.2.2.2.2.2.2.2.2.2.2.2)
          p2.2.2.2.2.2.2.2.2.2.2.2.2)
          p4.2.2.2.2.2.2.2.2.2.2.2.2)
          p3.2.2.2.2.2.2.2.2.2.2.2.2)
          p5.2.2.2.2.2.2.2.2.2.2.2.2)
          p6.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hne, m7, hm7, hdisj⟩ := canMsFast_sound hok
    obtain ⟨ws, hws_disj, _⟩ := walks_cons_of_covers hcov hne hdisj (p7.2.2.2.2.2.2.2.2.2.2.2.2 m7 hm7)
    exact routable21_of_pairs_walks src _ hmem_rev ws hws_disj
  cases hl0 : canMsFast _ (entOf 7 (src 7)).ms
  · rw [hl0, cond_false] at h7
    cases hl1 : tryLane4 8389640 _ _ _ _ _ _ _
    · rw [hl1, cond_false] at h7
      cases hl2 : tryLane4 3145856 _ _ _ _ _ _ _
      · rw [hl2, cond_false] at h7
        cases hl3 : tryLane4 4243456 _ _ _ _ _ _ _
        · rw [hl3, cond_false] at h7
          cases hl4 : tryLane4 4325384 _ _ _ _ _ _ _
          · rw [hl4, cond_false] at h7
            cases hl5 : tryLane4 8389248 _ _ _ _ _ _ _
            · rw [hl5, cond_false] at h7
              cases hdfs : dfsRoute [m70, (entOf 1 (src 1)).ms, (entOf 2 (src 2)).ms, (entOf 4 (src 4)).ms,
                  (entOf 3 (src 3)).ms, (entOf 5 (src 5)).ms, (entOf 6 (src 6)).ms, (entOf 7 (src 7)).ms] 0
              · rw [hdfs, cond_false] at h7
                exfalso
                apply hnb
                have hmem9 := mem_of_memListNat h7
                have hmem72 := mem_of_memListNat (allList_mem bad9_subset_bad72 _ hmem9)
                simp only [encReq8, p3.2.1, p5.2.1, p6.2.1, p7.2.1] at hmem72
                have henc : 7 + (src 1).val * 8 + (src 2).val * 64 + (src 3).val * 512 +
                    (src 4).val * 4096 + (src 5).val * 32768 + (src 6).val * 262144 + (src 7).val * 2097152 =
                    encReq src := by
                  unfold encReq; rw [hs0]; rfl
                rwa [henc] at hmem72
              · let pairsDfs : List (Fin 8 × Fin 8) :=
                  [(src 0, 0), (src 1, 1), (src 2, 2), (src 4, 4), (src 3, 3), (src 5, 5), (src 6, 6), (src 7, 7)]
                have hmemDfs : ∀ t : Fin 8, (src t, t) ∈ pairsDfs := by intro t; fin_cases t <;> simp [pairsDfs]
                have hval_dfs : ∀ i : Fin pairsDfs.length,
                    ∀ m ∈ ([m70, (entOf 1 (src 1)).ms, (entOf 2 (src 2)).ms, (entOf 4 (src 4)).ms,
                      (entOf 3 (src 3)).ms, (entOf 5 (src 5)).ms, (entOf 6 (src 6)).ms, (entOf 7 (src 7)).ms])[i.val]'(i.isLt),
                    ValidMask (pairsDfs[i]).1 (pairsDfs[i]).2 m := by
                  intro i m hm
                  fin_cases i
                  · simp [pairsDfs, hs0]; exact p0.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p1.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p2.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p4.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p3.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p5.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p6.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                  · simp [pairsDfs]; exact p7.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                obtain ⟨ws, hdisj, _⟩ := dfsRoute_sound _ pairsDfs 0 rfl hval_dfs hdfs
                exact routable21_of_pairs_walks src pairsDfs hmemDfs ws hdisj
            · exact finish_lane 8389248 (by decide) hl5
          · exact finish_lane 4325384 (by decide) hl4
        · exact finish_lane 4243456 (by decide) hl3
      · exact finish_lane 3145856 (by decide) hl2
    · exact finish_lane 8389640 (by decide) hl1
  · exact finish_lane 2637824 (by decide) hl0

lemma eachU_tbl2_of_all {f : UEnt → Bool}
    (h0 : f (entOf 2 0) = true) (h1 : f (entOf 2 1) = true) (h2 : f (entOf 2 2) = true)
    (h3 : f (entOf 2 3) = true) (h4 : f (entOf 2 4) = true) (h5 : f (entOf 2 5) = true)
    (h6 : f (entOf 2 6) = true) (h7 : f (entOf 2 7) = true) :
    eachU f tbl2 = true := by
  simp only [tbl2, eachU]
  change (bif f (entOf 2 0) then bif f (entOf 2 1) then bif f (entOf 2 2) then bif f (entOf 2 3) then
    bif f (entOf 2 4) then bif f (entOf 2 5) then bif f (entOf 2 6) then bif f (entOf 2 7) then true
    else false else false else false else false else false else false else false else false) = true
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 100000 in
theorem c4_0_0 : checkCase4Pair (entOf 1 0) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_1 : checkCase4Pair (entOf 1 0) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_2 : checkCase4Pair (entOf 1 0) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_3 : checkCase4Pair (entOf 1 0) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_4 : checkCase4Pair (entOf 1 0) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_5 : checkCase4Pair (entOf 1 0) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_6 : checkCase4Pair (entOf 1 0) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_0_7 : checkCase4Pair (entOf 1 0) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_0 : checkCase4Slice (entOf 1 0) = true := eachU_tbl2_of_all c4_0_0 c4_0_1 c4_0_2 c4_0_3 c4_0_4 c4_0_5 c4_0_6 c4_0_7
set_option maxRecDepth 100000 in
theorem c4_1_0 : checkCase4Pair (entOf 1 1) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_1 : checkCase4Pair (entOf 1 1) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_2 : checkCase4Pair (entOf 1 1) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_3 : checkCase4Pair (entOf 1 1) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_4 : checkCase4Pair (entOf 1 1) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_5 : checkCase4Pair (entOf 1 1) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_6 : checkCase4Pair (entOf 1 1) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_1_7 : checkCase4Pair (entOf 1 1) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_1 : checkCase4Slice (entOf 1 1) = true := eachU_tbl2_of_all c4_1_0 c4_1_1 c4_1_2 c4_1_3 c4_1_4 c4_1_5 c4_1_6 c4_1_7
set_option maxRecDepth 100000 in
theorem c4_2_0 : checkCase4Pair (entOf 1 2) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_1 : checkCase4Pair (entOf 1 2) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_2 : checkCase4Pair (entOf 1 2) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_3 : checkCase4Pair (entOf 1 2) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_4 : checkCase4Pair (entOf 1 2) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_5 : checkCase4Pair (entOf 1 2) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_6 : checkCase4Pair (entOf 1 2) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_2_7 : checkCase4Pair (entOf 1 2) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_2 : checkCase4Slice (entOf 1 2) = true := eachU_tbl2_of_all c4_2_0 c4_2_1 c4_2_2 c4_2_3 c4_2_4 c4_2_5 c4_2_6 c4_2_7
set_option maxRecDepth 100000 in
theorem c4_3_0 : checkCase4Pair (entOf 1 3) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_1 : checkCase4Pair (entOf 1 3) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_2 : checkCase4Pair (entOf 1 3) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_3 : checkCase4Pair (entOf 1 3) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_4 : checkCase4Pair (entOf 1 3) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_5 : checkCase4Pair (entOf 1 3) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_6 : checkCase4Pair (entOf 1 3) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_3_7 : checkCase4Pair (entOf 1 3) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_3 : checkCase4Slice (entOf 1 3) = true := eachU_tbl2_of_all c4_3_0 c4_3_1 c4_3_2 c4_3_3 c4_3_4 c4_3_5 c4_3_6 c4_3_7
set_option maxRecDepth 100000 in
theorem c4_4_0 : checkCase4Pair (entOf 1 4) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_1 : checkCase4Pair (entOf 1 4) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_2 : checkCase4Pair (entOf 1 4) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_3 : checkCase4Pair (entOf 1 4) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_4 : checkCase4Pair (entOf 1 4) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_5 : checkCase4Pair (entOf 1 4) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_6 : checkCase4Pair (entOf 1 4) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_4_7 : checkCase4Pair (entOf 1 4) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_4 : checkCase4Slice (entOf 1 4) = true := eachU_tbl2_of_all c4_4_0 c4_4_1 c4_4_2 c4_4_3 c4_4_4 c4_4_5 c4_4_6 c4_4_7
set_option maxRecDepth 100000 in
theorem c4_5_0 : checkCase4Pair (entOf 1 5) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_1 : checkCase4Pair (entOf 1 5) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_2 : checkCase4Pair (entOf 1 5) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_3 : checkCase4Pair (entOf 1 5) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_4 : checkCase4Pair (entOf 1 5) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_5 : checkCase4Pair (entOf 1 5) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_6 : checkCase4Pair (entOf 1 5) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_5_7 : checkCase4Pair (entOf 1 5) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_5 : checkCase4Slice (entOf 1 5) = true := eachU_tbl2_of_all c4_5_0 c4_5_1 c4_5_2 c4_5_3 c4_5_4 c4_5_5 c4_5_6 c4_5_7
set_option maxRecDepth 100000 in
theorem c4_6_0 : checkCase4Pair (entOf 1 6) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_1 : checkCase4Pair (entOf 1 6) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_2 : checkCase4Pair (entOf 1 6) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_3 : checkCase4Pair (entOf 1 6) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_4 : checkCase4Pair (entOf 1 6) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_5 : checkCase4Pair (entOf 1 6) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_6 : checkCase4Pair (entOf 1 6) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_6_7 : checkCase4Pair (entOf 1 6) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_6 : checkCase4Slice (entOf 1 6) = true := eachU_tbl2_of_all c4_6_0 c4_6_1 c4_6_2 c4_6_3 c4_6_4 c4_6_5 c4_6_6 c4_6_7
set_option maxRecDepth 100000 in
theorem c4_7_0 : checkCase4Pair (entOf 1 7) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_1 : checkCase4Pair (entOf 1 7) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_2 : checkCase4Pair (entOf 1 7) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_3 : checkCase4Pair (entOf 1 7) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_4 : checkCase4Pair (entOf 1 7) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_5 : checkCase4Pair (entOf 1 7) (entOf 2 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_6 : checkCase4Pair (entOf 1 7) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c4_7_7 : checkCase4Pair (entOf 1 7) (entOf 2 7) = true := by decide +kernel
theorem c4_s1_7 : checkCase4Slice (entOf 1 7) = true := eachU_tbl2_of_all c4_7_0 c4_7_1 c4_7_2 c4_7_3 c4_7_4 c4_7_5 c4_7_6 c4_7_7

lemma q3_case4 {src : Fin 8 → Fin 8} (h21 : Is21 src) (hnb : encReq src ∉ bad72)
    (hs0 : src 0 = 7) (hmin : isS3Min (src 1).val (src 2).val (src 4).val = true) :
    Routable21 src := by
  apply routable21_of_checkCase4Slice h21 hnb hs0 hmin
  have h1 : ∀ s1 : Fin 8, checkCase4Slice (entOf 1 s1) = true := by
    intro s1
    fin_cases s1
    · exact c4_s1_0
    · exact c4_s1_1
    · exact c4_s1_2
    · exact c4_s1_3
    · exact c4_s1_4
    · exact c4_s1_5
    · exact c4_s1_6
    · exact c4_s1_7
  exact h1 (src 1)

-- === Section 5c: Case 3 (src 0 = 3, all dist ≤ 2, swap(0,1)-canonical) ===

def isSwap01Min (a1 a2 : ℕ) : Bool :=
  let b1 := permBits a2 1 0 2
  let b2 := permBits a1 1 0 2
  bif Nat.blt a1 b1 then true
  else bif Nat.beq a1 b1 then Nat.ble a2 b2 else false

def tbl3Of (t : Fin 8) : List UEnt :=
  (tblOf t).filter (fun e => !(Nat.beq e.u (Nat.xor t.val 7)))

def tbl3_2 : List UEnt := [
  ⟨0, 1, 2, 2, 529, 2, 1056772, [2, 529, 1056772]⟩,
  ⟨1, 4, 8, 10, 528, 528, 10, [10, 528, 1056780, 3147792, 1089568, 49186, 3211296, 8454688]⟩,
  ⟨2, 16, 32, 0, 0, 0, 0, [0]⟩,
  ⟨3, 64, 128, 512, 1034, 512, 3147776, [512, 1034, 3147776]⟩,
  ⟨4, 256, 512, 1056768, 16386, 16386, 1056768, [1056768, 16386, 3215360, 8458752, 135178, 135696, 8659456, 16913]⟩,
  ⟨6, 4096, 8192, 1048576, 8651264, 1048576, 540674, [1048576, 8651264, 540674]⟩,
  ⟨7, 16384, 32768, 3145728, 8389120, 8389120, 3145728, [3145728, 8389120, 2637826, 5283840, 4243458, 4325386, 4325904, 8389642]⟩
]
def tbl3_3 : List UEnt := [
  ⟨0, 1, 2, 17, 66, 66, 17, [17, 66, 8454177, 8651010, 8458244, 135188, 8658948, 1056836]⟩,
  ⟨1, 4, 8, 16, 74, 16, 8454176, [16, 74, 8454176]⟩,
  ⟨2, 16, 32, 64, 145, 64, 8651008, [64, 145, 8651008]⟩,
  ⟨3, 64, 128, 0, 0, 0, 0, [0]⟩,
  ⟨5, 1024, 2048, 8454144, 131088, 131088, 8454144, [8454144, 131088, 8691712, 1089600, 49169, 49218, 3211328, 131146]⟩,
  ⟨6, 4096, 8192, 8650752, 1048640, 1048640, 8650752, [8650752, 1048640, 4587536, 8982528, 659472, 540689, 540738, 1048721]⟩,
  ⟨7, 16384, 32768, 8388608, 3145792, 8388608, 4325392, [8388608, 3145792, 4325392]⟩
]
def tbl3_4 : List UEnt := [
  ⟨0, 1, 2, 4, 32801, 4, 524546, [4, 32801, 524546]⟩,
  ⟨1, 4, 8, 12, 32800, 32800, 12, [12, 32800, 524554, 660, 525072, 2623504, 4229136, 2687008]⟩,
  ⟨2, 16, 32, 132, 524544, 524544, 132, [132, 524544, 1100, 33888, 2623552, 4229184, 32929, 4489472]⟩,
  ⟨4, 256, 512, 0, 0, 0, 0, [0]⟩,
  ⟨5, 1024, 2048, 32768, 2686976, 32768, 131084, [32768, 2686976, 131084]⟩,
  ⟨6, 4096, 8192, 524288, 4489216, 524288, 1048708, [524288, 4489216, 1048708]⟩,
  ⟨7, 16384, 32768, 2621440, 4227072, 4227072, 2621440, [2621440, 4227072, 3145860, 4325388, 8389252, 8913664, 8389644, 8422432]⟩
]
def tbl3_5 : List UEnt := [
  ⟨0, 1, 2, 33, 4100, 4100, 33, [33, 4100, 4196369, 1122, 4196418, 4456706, 528642, 4464644]⟩,
  ⟨1, 4, 8, 32, 4108, 32, 4196368, [32, 4108, 4196368]⟩,
  ⟨3, 64, 128, 1056, 4196352, 4196352, 1056, [1056, 4196352, 673, 4740, 4457216, 529152, 5132, 2627584]⟩,
  ⟨4, 256, 512, 4096, 4464640, 4096, 16417, [4096, 4464640, 16417]⟩,
  ⟨5, 1024, 2048, 0, 0, 0, 0, [0]⟩,
  ⟨6, 4096, 8192, 4456448, 528384, 528384, 4456448, [4456448, 528384, 8651808, 540705, 1049696, 5244992, 1048737, 1052804]⟩,
  ⟨7, 16384, 32768, 4194304, 2625536, 4194304, 8389664, [4194304, 2625536, 8389664]⟩
]
def tbl3_6 : List UEnt := [
  ⟨0, 1, 2, 258, 8196, 8196, 258, [258, 8196, 785, 2099217, 40993, 2162721, 2099266, 2166788]⟩,
  ⟨2, 16, 32, 256, 2099264, 256, 8324, [256, 2099264, 8324]⟩,
  ⟨3, 64, 128, 768, 2099200, 2099200, 768, [768, 2099200, 8836, 1290, 9228, 42016, 2163744, 4237312]⟩,
  ⟨4, 256, 512, 8192, 2166784, 8192, 16642, [8192, 2166784, 16642]⟩,
  ⟨5, 1024, 2048, 40960, 2162688, 2162688, 40960, [40960, 2162688, 49410, 8454912, 131338, 139276, 131856, 2230288]⟩,
  ⟨6, 4096, 8192, 0, 0, 0, 0, [0]⟩,
  ⟨7, 16384, 32768, 2097152, 4235264, 2097152, 8389376, [2097152, 4235264, 8389376]⟩
]
def tbl3_7 : List UEnt := [
  ⟨1, 4, 8, 2064, 65568, 65568, 2064, [2064, 65568, 2122, 262410, 69644, 270348, 262928, 303136]⟩,
  ⟨2, 16, 32, 2112, 262400, 262400, 2112, [2112, 262400, 66656, 2193, 65697, 69764, 270468, 594176]⟩,
  ⟨3, 64, 128, 2048, 262912, 2048, 66592, [2048, 262912, 66592]⟩,
  ⟨4, 256, 512, 69632, 270336, 270336, 69632, [69632, 270336, 137232, 1058880, 18449, 81953, 18498, 278786]⟩,
  ⟨5, 1024, 2048, 65536, 303104, 65536, 133136, [65536, 303104, 133136]⟩,
  ⟨6, 4096, 8192, 262144, 593920, 262144, 1050688, [262144, 593920, 1050688]⟩,
  ⟨7, 16384, 32768, 0, 0, 0, 0, [0]⟩
]
lemma tbl3_2_eq : tbl3_2 = tbl3Of 2 := rfl
lemma tbl3_3_eq : tbl3_3 = tbl3Of 3 := rfl
lemma tbl3_4_eq : tbl3_4 = tbl3Of 4 := rfl
lemma tbl3_5_eq : tbl3_5 = tbl3Of 5 := rfl
lemma tbl3_6_eq : tbl3_6 = tbl3Of 6 := rfl
lemma tbl3_7_eq : tbl3_7 = tbl3Of 7 := rfl

lemma entOf_mem_tbl3Of {t s : Fin 8} (hd : dist3 s t ≤ 2) : entOf t s ∈ tbl3Of t := by
  unfold tbl3Of
  rw [List.mem_filter]
  refine ⟨(entOf_props t s).1, ?_⟩
  rw [(entOf_props t s).2.1]
  have hne : s.val ≠ Nat.xor t.val 7 := by
    intro heq
    have h3 : dist3 s t = 3 := by
      unfold dist3
      fin_cases t <;> fin_cases s <;> simp_all <;> decide
    omega
  cases h : Nat.beq s.val (Nat.xor t.val 7)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hne

def m30 : List ℕ := [640, 1032, 541440, 50208, 2639872, 3147904, 4245504, 4327432]

def tryLane3 (m0 : ℕ) (e1 e2 e3 e4 e5 e6 e7 : UEnt) : Bool :=
  canMsFast (gstepMsFast e6.ms (gstepMsFast e5.ms (gstepMsFast e4.ms
    (gstepMsFast e3.ms (gstepMsFast e2.ms (gstepMsFast e1.ms m0)))))) e7.ms

def checkCase3Pair (e1 e2 : UEnt) : Bool :=
  let c0 := Nat.add 64 e1.pw
  let g0_0 := gstepMsFast e1.ms 640
  bif !(Nat.beq (Nat.land c0 e2.fmask) 0) || !(isSwap01Min e1.u e2.u) then true else
  frc (Nat.add c0 e2.pw) fun c2 =>
  frc (gstepMsFast e2.ms g0_0) fun g0_2 =>
  eachU (fun e3 => bif !(Nat.beq (Nat.land c2 e3.fmask) 0) then true else
  frc (Nat.add c2 e3.pw) fun c3 =>
  frc (gstepMsFast e3.ms g0_2) fun g0_3 =>
  eachU (fun e4 => bif !(Nat.beq (Nat.land c3 e4.fmask) 0) then true else
  frc (Nat.add c3 e4.pw) fun c4 =>
  frc (gstepMsFast e4.ms g0_3) fun g0_4 =>
  eachU (fun e5 => bif !(Nat.beq (Nat.land c4 e5.fmask) 0) then true else
  frc (Nat.add c4 e5.pw) fun c5 =>
  frc (gstepMsFast e5.ms g0_4) fun g0_5 =>
  eachU (fun e6 => bif !(Nat.beq (Nat.land c5 e6.fmask) 0) then true else
  frc (Nat.add c5 e6.pw) fun c6 =>
  frc (gstepMsFast e6.ms g0_5) fun g0_6 =>
  eachU (fun e7 => bif !(Nat.beq (Nat.land c6 e7.fmask) 0) then true else
    bif canMsFast g0_6 e7.ms then true else
    bif tryLane3 1032 e1 e2 e3 e4 e5 e6 e7 then true else
    bif tryLane3 541440 e1 e2 e3 e4 e5 e6 e7 then true else
    bif tryLane3 50208 e1 e2 e3 e4 e5 e6 e7 then true else
    bif tryLane3 2639872 e1 e2 e3 e4 e5 e6 e7 then true else
    bif tryLane3 3147904 e1 e2 e3 e4 e5 e6 e7 then true else
    dfsRoute [m30, e1.ms, e2.ms, e3.ms, e4.ms, e5.ms, e6.ms, e7.ms] 0
  ) tbl3_7) tbl3_6) tbl3_5) tbl3_4) tbl3_3

def checkCase3Slice (e1 : UEnt) : Bool := eachU (checkCase3Pair e1) tbl3_2

lemma routable21_of_checkCase3Slice {src : Fin 8 → Fin 8}
    (h21 : Is21 src) (hd : ∀ t : Fin 8, dist3 (src t) t ≤ 2)
    (hs0 : src 0 = 3) (hmin : isSwap01Min (src 1).val (src 2).val = true)
    (hchk : checkCase3Slice (entOf 1 (src 1)) = true) :
    Routable21 src := by
  have p0 := entOf_props 0 3
  have p1 := entOf_props 1 (src 1)
  have p2 := entOf_props 2 (src 2)
  have p3 := entOf_props 3 (src 3)
  have p4 := entOf_props 4 (src 4)
  have p5 := entOf_props 5 (src 5)
  have p6 := entOf_props 6 (src 6)
  have p7 := entOf_props 7 (src 7)
  have hf2 : Nat.land (encCnt ([0, 1].map src)) (entOf 2 (src 2)).fmask = 0 := by
    rw [p2.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1] 2 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf3 : Nat.land (encCnt ([0, 1, 2].map src)) (entOf 3 (src 3)).fmask = 0 := by
    rw [p3.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2] 3 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf4 : Nat.land (encCnt ([0, 1, 2, 3].map src)) (entOf 4 (src 4)).fmask = 0 := by
    rw [p4.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 3] 4 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf5 : Nat.land (encCnt ([0, 1, 2, 3, 4].map src)) (entOf 5 (src 5)).fmask = 0 := by
    rw [p5.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 3, 4] 5 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf6 : Nat.land (encCnt ([0, 1, 2, 3, 4, 5].map src)) (entOf 6 (src 6)).fmask = 0 := by
    rw [p6.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 3, 4, 5] 6 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hf7 : Nat.land (encCnt ([0, 1, 2, 3, 4, 5, 6].map src)) (entOf 7 (src 7)).fmask = 0 := by
    rw [p7.2.2.2.1]
    have ⟨hlt, hle⟩ := count_prefix_lt_two h21 [0, 1, 2, 3, 4, 5, 6] 7 (by decide) (by decide)
    exact land_fmask_eq_zero _ _ hle hlt
  have hc0 : Nat.add 64 (entOf 1 (src 1)).pw = encCnt ([0, 1].map src) := by
    simp [encCnt, hs0, p1.2.2.1]
  unfold checkCase3Slice at hchk
  have h2 := eachU_mem hchk (entOf 2 (src 2)) (tbl3_2_eq ▸ entOf_mem_tbl3Of (hd 2))
  unfold checkCase3Pair at h2
  dsimp only at h2
  rw [hc0, hf2, Nat.beq_refl, Bool.not_true, p1.2.1, p2.2.1, hmin, Bool.not_true, Bool.false_or, cond_false, frc_eq, frc_eq] at h2
  have hc2 : Nat.add (encCnt ([0, 1].map src)) (entOf 2 (src 2)).pw = encCnt ([0, 1, 2].map src) := by
    simp [encCnt, p2.2.2.1]
  have h3 := eachU_mem h2 (entOf 3 (src 3)) (tbl3_3_eq ▸ entOf_mem_tbl3Of (hd 3))
  rw [hc2, hf3, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h3
  have hc3 : Nat.add (encCnt ([0, 1, 2].map src)) (entOf 3 (src 3)).pw = encCnt ([0, 1, 2, 3].map src) := by
    simp [encCnt, p3.2.2.1]
  have h4 := eachU_mem h3 (entOf 4 (src 4)) (tbl3_4_eq ▸ entOf_mem_tbl3Of (hd 4))
  rw [hc3, hf4, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h4
  have hc4 : Nat.add (encCnt ([0, 1, 2, 3].map src)) (entOf 4 (src 4)).pw = encCnt ([0, 1, 2, 3, 4].map src) := by
    simp [encCnt, p4.2.2.1]
  have h5 := eachU_mem h4 (entOf 5 (src 5)) (tbl3_5_eq ▸ entOf_mem_tbl3Of (hd 5))
  rw [hc4, hf5, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h5
  have hc5 : Nat.add (encCnt ([0, 1, 2, 3, 4].map src)) (entOf 5 (src 5)).pw = encCnt ([0, 1, 2, 3, 4, 5].map src) := by
    simp [encCnt, p5.2.2.1]
  have h6 := eachU_mem h5 (entOf 6 (src 6)) (tbl3_6_eq ▸ entOf_mem_tbl3Of (hd 6))
  rw [hc5, hf6, Nat.beq_refl, Bool.not_true, cond_false, frc_eq, frc_eq] at h6
  have hc6 : Nat.add (encCnt ([0, 1, 2, 3, 4, 5].map src)) (entOf 6 (src 6)).pw = encCnt ([0, 1, 2, 3, 4, 5, 6].map src) := by
    simp [encCnt, p6.2.2.1]
  have h7 := eachU_mem h6 (entOf 7 (src 7)) (tbl3_7_eq ▸ entOf_mem_tbl3Of (hd 7))
  rw [hc6, hf7, Nat.beq_refl, Bool.not_true, cond_false] at h7
  have hmem_rev : ∀ t : Fin 8, (src t, t) ∈
      ([(src 7, (7 : Fin 8)), (src 6, 6), (src 5, 5), (src 4, 4),
        (src 3, 3), (src 2, 2), (src 1, 1), (3, 0)] : List (Fin 8 × Fin 8)) := by
    intro t; fin_cases t <;> simp [hs0]
  have finish_lane : ∀ (m0 : ℕ), m0 ∈ m30 →
      canMsFast (gstepMsFast (entOf 6 (src 6)).ms (gstepMsFast (entOf 5 (src 5)).ms
        (gstepMsFast (entOf 4 (src 4)).ms (gstepMsFast (entOf 3 (src 3)).ms
        (gstepMsFast (entOf 2 (src 2)).ms (gstepMsFast (entOf 1 (src 1)).ms m0)))))) (entOf 7 (src 7)).ms = true →
      Routable21 src := by
    intro m0 hm0 hok
    have hcov : Covers (gstepMsFast (entOf 6 (src 6)).ms (gstepMsFast (entOf 5 (src 5)).ms
        (gstepMsFast (entOf 4 (src 4)).ms (gstepMsFast (entOf 3 (src 3)).ms
        (gstepMsFast (entOf 2 (src 2)).ms (gstepMsFast (entOf 1 (src 1)).ms m0))))))
        [(src 6, 6), (src 5, 5), (src 4, 4), (src 3, 3), (src 2, 2), (src 1, 1), (3, 0)] :=
      covers_gstepMsFast (covers_gstepMsFast (covers_gstepMsFast (covers_gstepMsFast
        (covers_gstepMsFast (covers_gstepMsFast
          (covers_singleton (p0.2.2.2.2.2.2.2.2.2.2.2.2 m0 hm0))
          p1.2.2.2.2.2.2.2.2.2.2.2.2)
          p2.2.2.2.2.2.2.2.2.2.2.2.2)
          p3.2.2.2.2.2.2.2.2.2.2.2.2)
          p4.2.2.2.2.2.2.2.2.2.2.2.2)
          p5.2.2.2.2.2.2.2.2.2.2.2.2)
          p6.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hne, m7, hm7, hdisj⟩ := canMsFast_sound hok
    obtain ⟨ws, hws_disj, _⟩ := walks_cons_of_covers hcov hne hdisj (p7.2.2.2.2.2.2.2.2.2.2.2.2 m7 hm7)
    exact routable21_of_pairs_walks src _ hmem_rev ws hws_disj
  cases hl0 : canMsFast _ (entOf 7 (src 7)).ms
  · rw [hl0, cond_false] at h7
    cases hl1 : tryLane3 1032 _ _ _ _ _ _ _
    · rw [hl1, cond_false] at h7
      cases hl2 : tryLane3 541440 _ _ _ _ _ _ _
      · rw [hl2, cond_false] at h7
        cases hl3 : tryLane3 50208 _ _ _ _ _ _ _
        · rw [hl3, cond_false] at h7
          cases hl4 : tryLane3 2639872 _ _ _ _ _ _ _
          · rw [hl4, cond_false] at h7
            cases hl5 : tryLane3 3147904 _ _ _ _ _ _ _
            · rw [hl5, cond_false] at h7
              let pairsDfs : List (Fin 8 × Fin 8) :=
                [(src 0, 0), (src 1, 1), (src 2, 2), (src 3, 3), (src 4, 4), (src 5, 5), (src 6, 6), (src 7, 7)]
              have hmemDfs : ∀ t : Fin 8, (src t, t) ∈ pairsDfs := by intro t; fin_cases t <;> simp [pairsDfs]
              have hval_dfs : ∀ i : Fin pairsDfs.length,
                  ∀ m ∈ ([m30, (entOf 1 (src 1)).ms, (entOf 2 (src 2)).ms, (entOf 3 (src 3)).ms,
                    (entOf 4 (src 4)).ms, (entOf 5 (src 5)).ms, (entOf 6 (src 6)).ms, (entOf 7 (src 7)).ms])[i.val]'(i.isLt),
                  ValidMask (pairsDfs[i]).1 (pairsDfs[i]).2 m := by
                intro i m hm
                fin_cases i
                · simp [pairsDfs, hs0]; exact p0.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p1.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p2.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p3.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p4.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p5.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p6.2.2.2.2.2.2.2.2.2.2.2.2 m hm
                · simp [pairsDfs]; exact p7.2.2.2.2.2.2.2.2.2.2.2.2 m hm
              obtain ⟨ws, hdisj, _⟩ := dfsRoute_sound _ pairsDfs 0 rfl hval_dfs h7
              exact routable21_of_pairs_walks src pairsDfs hmemDfs ws hdisj
            · exact finish_lane 3147904 (by decide) hl5
          · exact finish_lane 2639872 (by decide) hl4
        · exact finish_lane 50208 (by decide) hl3
      · exact finish_lane 541440 (by decide) hl2
    · exact finish_lane 1032 (by decide) hl1
  · exact finish_lane 640 (by decide) hl0

lemma eachU_tbl3_2_of_all {f : UEnt → Bool}
    (h0 : f (entOf 2 0) = true) (h1 : f (entOf 2 1) = true) (h2 : f (entOf 2 2) = true)
    (h3 : f (entOf 2 3) = true) (h4 : f (entOf 2 4) = true)
    (h6 : f (entOf 2 6) = true) (h7 : f (entOf 2 7) = true) :
    eachU f tbl3_2 = true := by
  simp only [tbl3_2, eachU]
  change (bif f (entOf 2 0) then bif f (entOf 2 1) then bif f (entOf 2 2) then bif f (entOf 2 3) then
    bif f (entOf 2 4) then bif f (entOf 2 6) then bif f (entOf 2 7) then true
    else false else false else false else false else false else false else false) = true
  simp [h0, h1, h2, h3, h4, h6, h7]

set_option maxRecDepth 100000 in
theorem c3_0_0 : checkCase3Pair (entOf 1 0) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_1 : checkCase3Pair (entOf 1 0) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_2 : checkCase3Pair (entOf 1 0) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_3 : checkCase3Pair (entOf 1 0) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_4 : checkCase3Pair (entOf 1 0) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_6 : checkCase3Pair (entOf 1 0) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_0_7 : checkCase3Pair (entOf 1 0) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_0 : checkCase3Slice (entOf 1 0) = true := eachU_tbl3_2_of_all c3_0_0 c3_0_1 c3_0_2 c3_0_3 c3_0_4 c3_0_6 c3_0_7
set_option maxRecDepth 100000 in
theorem c3_1_0 : checkCase3Pair (entOf 1 1) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_1 : checkCase3Pair (entOf 1 1) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_2 : checkCase3Pair (entOf 1 1) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_3 : checkCase3Pair (entOf 1 1) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_4 : checkCase3Pair (entOf 1 1) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_6 : checkCase3Pair (entOf 1 1) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_1_7 : checkCase3Pair (entOf 1 1) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_1 : checkCase3Slice (entOf 1 1) = true := eachU_tbl3_2_of_all c3_1_0 c3_1_1 c3_1_2 c3_1_3 c3_1_4 c3_1_6 c3_1_7
set_option maxRecDepth 100000 in
theorem c3_2_0 : checkCase3Pair (entOf 1 2) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_1 : checkCase3Pair (entOf 1 2) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_2 : checkCase3Pair (entOf 1 2) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_3 : checkCase3Pair (entOf 1 2) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_4 : checkCase3Pair (entOf 1 2) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_6 : checkCase3Pair (entOf 1 2) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_2_7 : checkCase3Pair (entOf 1 2) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_2 : checkCase3Slice (entOf 1 2) = true := eachU_tbl3_2_of_all c3_2_0 c3_2_1 c3_2_2 c3_2_3 c3_2_4 c3_2_6 c3_2_7
set_option maxRecDepth 100000 in
theorem c3_3_0 : checkCase3Pair (entOf 1 3) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_1 : checkCase3Pair (entOf 1 3) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_2 : checkCase3Pair (entOf 1 3) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_3 : checkCase3Pair (entOf 1 3) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_4 : checkCase3Pair (entOf 1 3) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_6 : checkCase3Pair (entOf 1 3) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_3_7 : checkCase3Pair (entOf 1 3) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_3 : checkCase3Slice (entOf 1 3) = true := eachU_tbl3_2_of_all c3_3_0 c3_3_1 c3_3_2 c3_3_3 c3_3_4 c3_3_6 c3_3_7
set_option maxRecDepth 100000 in
theorem c3_4_0 : checkCase3Pair (entOf 1 4) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_1 : checkCase3Pair (entOf 1 4) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_2 : checkCase3Pair (entOf 1 4) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_3 : checkCase3Pair (entOf 1 4) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_4 : checkCase3Pair (entOf 1 4) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_6 : checkCase3Pair (entOf 1 4) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_4_7 : checkCase3Pair (entOf 1 4) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_4 : checkCase3Slice (entOf 1 4) = true := eachU_tbl3_2_of_all c3_4_0 c3_4_1 c3_4_2 c3_4_3 c3_4_4 c3_4_6 c3_4_7
set_option maxRecDepth 100000 in
theorem c3_5_0 : checkCase3Pair (entOf 1 5) (entOf 2 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_1 : checkCase3Pair (entOf 1 5) (entOf 2 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_2 : checkCase3Pair (entOf 1 5) (entOf 2 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_3 : checkCase3Pair (entOf 1 5) (entOf 2 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_4 : checkCase3Pair (entOf 1 5) (entOf 2 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_6 : checkCase3Pair (entOf 1 5) (entOf 2 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c3_5_7 : checkCase3Pair (entOf 1 5) (entOf 2 7) = true := by decide +kernel
theorem c3_s1_5 : checkCase3Slice (entOf 1 5) = true := eachU_tbl3_2_of_all c3_5_0 c3_5_1 c3_5_2 c3_5_3 c3_5_4 c3_5_6 c3_5_7
set_option maxRecDepth 100000 in
theorem c3_s1_7 : checkCase3Slice (entOf 1 7) = true := by decide +kernel

lemma q3_case3 {src : Fin 8 → Fin 8} (h21 : Is21 src) (hd : ∀ t : Fin 8, dist3 (src t) t ≤ 2)
    (hs0 : src 0 = 3) (hmin : isSwap01Min (src 1).val (src 2).val = true) :
    Routable21 src := by
  apply routable21_of_checkCase3Slice h21 hd hs0 hmin
  have hs1_ne6 : src 1 ≠ 6 := by
    intro h6
    have := hd 1
    rw [h6] at this
    have : dist3 6 1 = 3 := by decide
    omega
  have h1 : ∀ s1 : Fin 8, s1 ≠ 6 → checkCase3Slice (entOf 1 s1) = true := by
    intro s1 hs1
    fin_cases s1
    · exact c3_s1_0
    · exact c3_s1_1
    · exact c3_s1_2
    · exact c3_s1_3
    · exact c3_s1_4
    · exact c3_s1_5
    · exact absurd rfl hs1
    · exact c3_s1_7
  exact h1 (src 1) hs1_ne6

-- === Section 5d: Canonicalization & Complete Q_3 2-1 Routability ===

lemma dist3_le_three (a b : Fin 8) : dist3 a b ≤ 3 := by
  fin_cases a <;> fin_cases b <;> decide

lemma swap01_canon (a1 a2 : Fin 8) :
    isSwap01Min a1.val a2.val = true ∨
    isSwap01Min (permBits a2.val 1 0 2) (permBits a1.val 1 0 2) = true := by
  fin_cases a1 <;> fin_cases a2 <;> decide

def lexKey3 (src : Fin 8 → Fin 8) : ℕ :=
  (src 1).val * 64 + (src 2).val * 8 + (src 4).val

lemma lexLe3_of_key {a1 a2 a4 b1 b2 b4 : Fin 8}
    (h : a1.val * 64 + a2.val * 8 + a4.val ≤ b1.val * 64 + b2.val * 8 + b4.val) :
    lexLe3 a1.val a2.val a4.val b1.val b2.val b4.val = true := by
  have ha1 := a1.isLt; have ha2 := a2.isLt; have ha4 := a4.isLt
  have hb1 := b1.isLt; have hb2 := b2.isLt; have hb4 := b4.isLt
  unfold lexLe3
  cases h1 : Nat.blt a1.val b1.val
  · have h1' : ¬ (a1.val < b1.val) := fun hx => by rw [Nat.blt_eq.mpr hx] at h1; exact Bool.noConfusion h1
    have he1 : a1.val = b1.val := by omega
    rw [cond_false, he1, Nat.beq_refl, cond_true]
    cases h2 : Nat.blt a2.val b2.val
    · have h2' : ¬ (a2.val < b2.val) := fun hx => by rw [Nat.blt_eq.mpr hx] at h2; exact Bool.noConfusion h2
      have he2 : a2.val = b2.val := by omega
      rw [cond_false, he2, Nat.beq_refl, cond_true]
      exact Nat.ble_eq.mpr (by omega)
    · rfl
  · rfl

lemma perm3_comp_exists (p1 p2 : Fin 6) :
    ∃ p3 : Fin 6, ∀ x : Fin 8, autIdx 0 (perm3 p1) (autIdx 0 (perm3 p2) x) = autIdx 0 (perm3 p3) x := by
  revert p1 p2; decide

lemma conjSrc_zero_comp (p1 p2 : Fin 6) (src : Fin 8 → Fin 8) :
    ∃ p3 : Fin 6, conjSrc 0 (perm3 p1) (conjSrc 0 (perm3 p2) src) = conjSrc 0 (perm3 p3) src := by
  obtain ⟨p3, hp3⟩ := perm3_comp_exists p1 p2
  refine ⟨p3, ?_⟩
  funext t
  unfold conjSrc
  have hsymm : (autIdx 0 (perm3 p2)).symm ((autIdx 0 (perm3 p1)).symm t) =
      (autIdx 0 (perm3 p3)).symm t := by
    apply (autIdx 0 (perm3 p3)).injective
    rw [Equiv.apply_symm_apply, ← hp3, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hsymm, hp3]

/-- Main Q_3 theorem: every 2-1 request on Q_3 outside bad72 is routable. -/
theorem q3_21_routable (src : Fin 8 → Fin 8) (h21 : Is21 src) (hnb : encReq src ∉ bad72) :
    Routable21 src := by
  obtain ⟨t₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun t : Fin 8 => dist3 (src t) t) Finset.univ_nonempty
  have hd_le3 : dist3 (src t₀) t₀ ≤ 3 := dist3_le_three _ _
  by_cases hd1 : dist3 (src t₀) t₀ ≤ 1
  · exact routable21_of_dist_le_one (fun t => le_trans (hmax t (Finset.mem_univ t)) hd1)
  · let src₁ := conjSrc t₀ (perm3 0) src
    have h21_1 : Is21 src₁ := is21_conjSrc t₀ (perm3 0) h21
    have hnb_1 : encReq src₁ ∉ bad72 := not_bad72_conjSrc t₀ 0 hnb
    have hsym0 : (autIdx t₀ (perm3 0)).symm 0 = t₀ := by fin_cases t₀ <;> decide
    have hd0 : dist3 (src₁ 0) 0 = dist3 (src t₀) t₀ := by
      rw [dist3_conjSrc, hsym0]
    have hmax1 : ∀ t : Fin 8, dist3 (src₁ t) t ≤ dist3 (src t₀) t₀ := by
      intro t
      rw [dist3_conjSrc]
      exact hmax _ (Finset.mem_univ _)
    apply routable21_of_conjSrc t₀ (perm3 0)
    by_cases hd2 : dist3 (src t₀) t₀ = 2
    · have hs1_0 : src₁ 0 = 3 ∨ src₁ 0 = 5 ∨ src₁ 0 = 6 := by
        have h : dist3 (src₁ 0) 0 = 2 := by rw [hd0, hd2]
        revert h
        generalize src₁ 0 = x
        fin_cases x <;> decide
      have hpi : ∃ pi : Fin 6, autIdx 0 (perm3 pi) (src₁ 0) = 3 := by
        rcases hs1_0 with h | h | h
        · exact ⟨0, by rw [h]; decide⟩
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨5, by rw [h]; decide⟩
      obtain ⟨pi, hpi⟩ := hpi
      let src₂ := conjSrc 0 (perm3 pi) src₁
      have h21_2 : Is21 src₂ := is21_conjSrc 0 (perm3 pi) h21_1
      have h0fix : (autIdx 0 (perm3 pi)).symm 0 = 0 := by fin_cases pi <;> decide
      have hs2_0 : src₂ 0 = 3 := by simp [src₂, conjSrc, h0fix, hpi]
      have hd_2 : ∀ t : Fin 8, dist3 (src₂ t) t ≤ 2 := by
        intro t; rw [dist3_conjSrc, ← hd2]; exact hmax1 _
      apply routable21_of_conjSrc 0 (perm3 pi)
      rcases swap01_canon (src₂ 1) (src₂ 2) with hmin | hmin
      · exact q3_case3 h21_2 hd_2 hs2_0 hmin
      · apply routable21_of_conjSrc 0 (perm3 2)
        have h21_3 : Is21 (conjSrc 0 (perm3 2) src₂) := is21_conjSrc 0 (perm3 2) h21_2
        have hd_3 : ∀ t : Fin 8, dist3 (conjSrc 0 (perm3 2) src₂ t) t ≤ 2 := by
          intro t; rw [dist3_conjSrc]; exact hd_2 _
        have hs3_0 : conjSrc 0 (perm3 2) src₂ 0 = 3 := by
          have : (autIdx 0 (perm3 2)).symm 0 = 0 := by decide
          simp [conjSrc, this, hs2_0]; decide
        have hs3_1 : (conjSrc 0 (perm3 2) src₂ 1).val = permBits (src₂ 2).val 1 0 2 := by
          have : (autIdx 0 (perm3 2)).symm 1 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have hs3_2 : (conjSrc 0 (perm3 2) src₂ 2).val = permBits (src₂ 1).val 1 0 2 := by
          have : (autIdx 0 (perm3 2)).symm 2 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        rw [← hs3_1, ← hs3_2] at hmin
        exact q3_case3 h21_3 hd_3 hs3_0 hmin
    · have hd3 : dist3 (src t₀) t₀ = 3 := by omega
      have hs1_0 : src₁ 0 = 7 := by
        have h : dist3 (src₁ 0) 0 = 3 := by rw [hd0, hd3]
        revert h
        generalize src₁ 0 = x
        fin_cases x <;> decide
      obtain ⟨pi, _, hmin_pi⟩ := Finset.exists_min_image Finset.univ
        (fun pi : Fin 6 => lexKey3 (conjSrc 0 (perm3 pi) src₁)) Finset.univ_nonempty
      let src₂ := conjSrc 0 (perm3 pi) src₁
      have h21_2 : Is21 src₂ := is21_conjSrc 0 (perm3 pi) h21_1
      have hnb_2 : encReq src₂ ∉ bad72 := not_bad72_conjSrc 0 pi hnb_1
      have hs2_0 : src₂ 0 = 7 := by
        have h0fix : (autIdx 0 (perm3 pi)).symm 0 = 0 := by fin_cases pi <;> decide
        have h7fix : autIdx 0 (perm3 pi) 7 = 7 := by fin_cases pi <;> decide
        simp [src₂, conjSrc, h0fix, hs1_0, h7fix]
      have hle_all : ∀ p' : Fin 6, lexKey3 src₂ ≤ lexKey3 (conjSrc 0 (perm3 p') src₂) := by
        intro p'
        obtain ⟨p3, hp3⟩ := conjSrc_zero_comp p' pi src₁
        rw [show conjSrc 0 (perm3 p') src₂ = conjSrc 0 (perm3 p3) src₁ from hp3]
        exact hmin_pi p3 (Finset.mem_univ p3)
      have hmin_s3 : isS3Min (src₂ 1).val (src₂ 2).val (src₂ 4).val = true := by
        unfold isS3Min
        have hstep : ∀ (p' : Fin 6),
            lexLe3 (src₂ 1).val (src₂ 2).val (src₂ 4).val
              (conjSrc 0 (perm3 p') src₂ 1).val
              (conjSrc 0 (perm3 p') src₂ 2).val
              (conjSrc 0 (perm3 p') src₂ 4).val = true :=
          fun p' => lexLe3_of_key (hle_all p')
        have h1 := hstep 1
        have h2 := hstep 2
        have h3 := hstep 3
        have h4 := hstep 4
        have h5 := hstep 5
        have e1_1 : (conjSrc 0 (perm3 1) src₂ 1).val = permBits (src₂ 1).val 0 2 1 := by
          have : (autIdx 0 (perm3 1)).symm 1 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e1_2 : (conjSrc 0 (perm3 1) src₂ 2).val = permBits (src₂ 4).val 0 2 1 := by
          have : (autIdx 0 (perm3 1)).symm 2 = 4 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e1_4 : (conjSrc 0 (perm3 1) src₂ 4).val = permBits (src₂ 2).val 0 2 1 := by
          have : (autIdx 0 (perm3 1)).symm 4 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e2_1 : (conjSrc 0 (perm3 2) src₂ 1).val = permBits (src₂ 2).val 1 0 2 := by
          have : (autIdx 0 (perm3 2)).symm 1 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e2_2 : (conjSrc 0 (perm3 2) src₂ 2).val = permBits (src₂ 1).val 1 0 2 := by
          have : (autIdx 0 (perm3 2)).symm 2 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e2_4 : (conjSrc 0 (perm3 2) src₂ 4).val = permBits (src₂ 4).val 1 0 2 := by
          have : (autIdx 0 (perm3 2)).symm 4 = 4 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e3_1 : (conjSrc 0 (perm3 3) src₂ 1).val = permBits (src₂ 2).val 1 2 0 := by
          have : (autIdx 0 (perm3 3)).symm 1 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e3_2 : (conjSrc 0 (perm3 3) src₂ 2).val = permBits (src₂ 4).val 1 2 0 := by
          have : (autIdx 0 (perm3 3)).symm 2 = 4 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e3_4 : (conjSrc 0 (perm3 3) src₂ 4).val = permBits (src₂ 1).val 1 2 0 := by
          have : (autIdx 0 (perm3 3)).symm 4 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e4_1 : (conjSrc 0 (perm3 4) src₂ 1).val = permBits (src₂ 4).val 2 0 1 := by
          have : (autIdx 0 (perm3 4)).symm 1 = 4 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e4_2 : (conjSrc 0 (perm3 4) src₂ 2).val = permBits (src₂ 1).val 2 0 1 := by
          have : (autIdx 0 (perm3 4)).symm 2 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e4_4 : (conjSrc 0 (perm3 4) src₂ 4).val = permBits (src₂ 2).val 2 0 1 := by
          have : (autIdx 0 (perm3 4)).symm 4 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e5_1 : (conjSrc 0 (perm3 5) src₂ 1).val = permBits (src₂ 4).val 2 1 0 := by
          have : (autIdx 0 (perm3 5)).symm 1 = 4 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e5_2 : (conjSrc 0 (perm3 5) src₂ 2).val = permBits (src₂ 2).val 2 1 0 := by
          have : (autIdx 0 (perm3 5)).symm 2 = 2 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        have e5_4 : (conjSrc 0 (perm3 5) src₂ 4).val = permBits (src₂ 1).val 2 1 0 := by
          have : (autIdx 0 (perm3 5)).symm 4 = 1 := by decide
          simp [conjSrc, this, ← autNat_eq, autNat]
        rw [e1_1, e1_2, e1_4] at h1
        rw [e2_1, e2_2, e2_4] at h2
        rw [e3_1, e3_2, e3_4] at h3
        rw [e4_1, e4_2, e4_4] at h4
        rw [e5_1, e5_2, e5_4] at h5
        simp [h1, h2, h3, h4, h5]
      apply routable21_of_conjSrc 0 (perm3 pi)
      exact q3_case4 h21_2 hnb_2 hs2_0 hmin_s3

end OMA.P_szymanski_n4

theorem OMA.solution : OMA.R_wp_szymanski_s_conjecture_R1_H2_R1.H1 :=
  OMA.P_szymanski_n4.h1_of_q3_21 OMA.P_szymanski_n4.q3_21_routable
