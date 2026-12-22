import OMAReductions.R_oeis_a082607_R1

/-!
Quantitative obstructions to coverage for A082607. The greedy finite-neighbor
observation was recorded by @RiverMint78 in the community notes (2026-11-28).
@anywheredoor discussed Pell families of common neighbors (2026-12-01).
The determinant estimate below concerns two different centers simultaneously.
-/
namespace OMA.R_oeis_a082607_R1_H2_R1
open Finset OMA.S_oeis_a082607

theorem injective_walk {a : ℕ → ℕ} (ha : IsA082607 a) : Function.Injective a := by
  intro i j h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this h.symm (Ne.symm hij) (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (ha.2 j).1.1 i (by omega) h

/-- The indices visiting a neighbor of an omitted center form a finite set. -/
theorem finite_hits {a : ℕ → ℕ} (ha : IsA082607 a) {k : ℕ}
    (hk : k ∉ Set.range a) :
    {i : ℕ | ∃ s : ℕ, k * a i = s^2+1}.Finite := by
  have hinj : Function.Injective (fun i : ℕ => a (i+1)) :=
    (injective_walk ha).comp (fun _ _ h => by simpa using h)
  apply ((Set.finite_Iic k).preimage hinj.injOn).subset
  intro i hi
  exact (ha.2 i).2 ⟨fun j _ e => hk ⟨j,e⟩, hi⟩

/-- For every root there is a full increasing quadratic progression of neighbors. -/
theorem root_progression {k : ℕ} (hk : InA008784 k) :
    ∃ s c : ℕ, k*c = s^2+1 := by
  obtain ⟨hk, x, hx⟩ := hk
  let : NeZero k := ⟨by omega⟩
  have hz : (((x.val^2+1 : ℕ) : ZMod k)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val,hx]
    simp
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨x.val,c,hc.symm⟩

theorem neighbor_admissible {v b s : ℕ} (hb : 0 < b) (he : v*b=s^2+1) :
    InA008784 b := by
  refine ⟨hb,(s : ZMod b),?_⟩
  have hh : ((v : ZMod b)*(b : ℕ) : ZMod b) = (s : ZMod b)^2+1 := by exact_mod_cast (congrArg (fun n : ℕ => (n : ZMod b)) he)
  rw [ZMod.natCast_self, mul_zero] at hh
  linear_combination -hh

theorem poly_edge {v b s : ℕ} (h : v*b=s^2+1) (t : ℕ) :
    v*(v*t^2+2*s*t+b) = (v*t+s)^2+1 := by
  calc _ = v*b + (v*t)^2+2*(v*t)*s := by ring
       _ = _ := by rw [h]; ring

theorem poly_strict {v b s : ℕ} (hv : 0 < v) :
    StrictMono (fun t : ℕ => v*t^2+2*s*t+b) := by
  apply strictMono_nat_of_lt_succ
  intro t
  nlinarith [Nat.zero_le (v*t), Nat.zero_le s]

/-- After a finite prefix every member of this family is omitted too. -/
theorem omitted_tail {a : ℕ → ℕ} (ha : IsA082607 a)
    {v b s : ℕ} (hv : 0 < v) (hm : v ∉ Set.range a) (he : v*b=s^2+1) :
    ∃ T : ℕ, ∀ t ≥ T, v*t^2+2*s*t+b ∉ Set.range a := by
  have hf := (finite_hits ha hm).image a
  obtain ⟨B,hB⟩ := hf.bddAbove
  refine ⟨B+1,?_⟩
  intro t ht ⟨i,hi⟩
  have hb := hB (show a i ∈ a '' {i : ℕ | ∃ s, v*a i=s^2+1} from
    ⟨i,⟨v*t+s,hi ▸ poly_edge he t⟩,rfl⟩)
  rw [hi] at hb
  have hle := (poly_strict (b:=b) (s:=s) hv).id_le t
  change t ≤ v*t^2+2*s*t+b at hle
  omega

/-- Two common neighbors in increasing order must be separated by a
positive proportion of the smaller one. -/
theorem common_gap {b c y z s t u v : ℕ} (hb : 0<b) (hc : b<c) (hy : 1<y) (hz : y<z)
    (h1 : b*y=s^2+1) (h2 : c*y=t^2+1) (h3 : b*z=u^2+1) (h4 : c*z=v^2+1) :
    y-1 ≤ (c-b)*(z-y) := by
  have hdet : (u*t)^2 + b*z + c*y = (s*v)^2 + b*y + c*z := by
    nlinarith only [congrArg₂ (·*·) h2 h3, congrArg₂ (·*·) h1 h4, h1,h2,h3,h4]
  have hp : 0 < (c-b)*(z-y) := Nat.mul_pos (by omega) (by omega)
  have hex : (c-b)*(z-y) + c*y + b*z = b*y+c*z := by
    zify [show b ≤ c by omega,show y ≤ z by omega]
    ring
  have hg : s*v < u*t := by
    by_contra! bad
    have hpow := Nat.pow_le_pow_left bad 2
    omega
  have hsq : y ≤ s^2+1 := by nlinarith [Nat.mul_le_mul_right y hb]
  have hsv : s ≤ v := by
    have hby : b*y ≤ c*z := Nat.mul_le_mul (by omega) (by omega)
    nlinarith [sq_nonneg s,sq_nonneg v]
  have hs2 : s^2 ≤ s*v := by simpa [pow_two] using Nat.mul_le_mul_left s hsv
  have hprod := Nat.mul_self_le_mul_self (show s*v+1 ≤ u*t by omega)
  nlinarith [show y-1+1=y by omega]

/-- Far out on a quadratic branch, two nearby parameters cannot both be
neighbors of the same distinct center of bounded size. -/
theorem isolated_hit {b c s v C D t i j : ℕ} (hb : 0<b) (hc : c ≠ b)
    (hC : b ≤ C ∧ c ≤ C) (he : b*v=s^2+1) (hij : i<j) (hj : j≤D)
    (ht : C*(2*b*D) + C*(b*D^2+2*s*D) + 3 ≤ t) :
    ¬ ((∃ u, c*(b*(t+i)^2+2*s*(t+i)+v)=u^2+1) ∧
       (∃ u, c*(b*(t+j)^2+2*s*(t+j)+v)=u^2+1)) := by
  let P := fun x : ℕ => b*x^2+2*s*x+v
  let y := P (t+i)
  let z := P (t+j)
  rintro ⟨⟨u,hu⟩,⟨w,hw⟩⟩
  change c*y=u^2+1 at hu
  change c*z=w^2+1 at hw
  have hcpos : 0<c := by
    by_contra! hz
    have hzero : c=0 := by omega
    rw [hzero, Nat.zero_mul] at hu
    omega
  have mono : StrictMono P := poly_strict hb
  have hyz : y<z := mono (by omega : t+i<t+j)
  have low : t^2 ≤ y := by
    have hmul := Nat.mul_le_mul_right (t^2) hb
    have hinc : P t ≤ y := mono.monotone (by omega : t ≤ t+i)
    dsimp [P] at hinc
    omega
  have ht1 : 2 ≤ t := by omega
  have hy : 1<y := by nlinarith [Nat.mul_self_le_mul_self ht1]
  have hby : b*y=(b*(t+i)+s)^2+1 := poly_edge he _
  have hbz : b*z=(b*(t+j)+s)^2+1 := poly_edge he _
  have hg : y-1 ≤ C*(z-y) := by
    rcases lt_or_gt_of_ne hc with h|h
    · exact (common_gap hcpos h hy hyz hu hby hw hbz).trans
        (Nat.mul_le_mul_right _ (by omega))
    · exact (common_gap hb h hy hyz hby hu hbz hw).trans
        (Nat.mul_le_mul_right _ (by omega))
  have hh : z ≤ P (t+D) := mono.monotone (Nat.add_le_add_left hj t)
  have hl : P t ≤ y := mono.monotone (by omega : t ≤ t+i)
  have hd : P (t+D) = P t + (2*b*D)*t + (b*D^2+2*s*D) := by dsimp [P]; ring
  have hdiff : z-y ≤ (2*b*D)*t + (b*D^2+2*s*D) := by omega
  have hupper := hg.trans (Nat.mul_le_mul_left C hdiff)
  rw [Nat.mul_add, ←Nat.mul_assoc] at hupper
  have hmajor := Nat.mul_le_mul_right t ht
  have hrem := Nat.mul_le_mul_left (C*(b*D^2+2*s*D)) (show 1≤t by omega)
  nlinarith [show y-1+1=y by omega]

/-- If an admissible v is missed, no finite set of centers can account for
all its missing descendants. In fact one explicit quadratic branch supplies
an escape in EVERY sufficiently late block of F.card+1 parameters. -/
theorem escaping_blocks {a : ℕ → ℕ} (ha : IsA082607 a) {v : ℕ}
    (hv : InA008784 v) (hm : v ∉ Set.range a) (F : Finset ℕ) :
    ∃ b s : ℕ, 0<b ∧ v*b=s^2+1 ∧ b ∉ Set.range a ∧
    ∃ N : ℕ, ∀ t ≥ N, ∃ i ≤ F.card,
      let y := b*(t+i)^2+2*s*(t+i)+v
      InA008784 y ∧ y ∉ Set.range a ∧ ∀ c ∈ F, ¬∃ u : ℕ, c*y=u^2+1 := by
  classical
  obtain ⟨r,d,hr⟩ := root_progression hv
  obtain ⟨T,hT⟩ := omitted_tail ha hv.1 hm hr
  let m := T + (∑ c ∈ F, c) + 1
  let b := v*m^2+2*r*m+d
  let s := v*m+r
  have hsum : (∑ c ∈ F,c) < b := by
    have h := (poly_strict (s:=r) (b:=d) hv.1).id_le m
    change m ≤ b at h
    dsimp [m] at h
    omega
  have hb : 0<b := by omega
  have hmiss : b ∉ Set.range a := hT m (by dsimp [m]; omega)
  have he : v*b=s^2+1 := poly_edge hr m
  have he' : b*v=s^2+1 := by simpa [mul_comm] using he
  obtain ⟨T',hT'⟩ := omitted_tail ha hb hmiss he'
  let N := b*(2*b*F.card) + b*(b*F.card^2+2*s*F.card) + 3
  refine ⟨b,s,hb,he,hmiss,max N T',?_⟩
  intro t ht
  have hN : N ≤ t := (le_max_left _ _).trans ht
  have hTt : T' ≤ t := (le_max_right _ _).trans ht
  let P := fun i : ℕ => b*(t+i)^2+2*s*(t+i)+v
  have had (i : ℕ) : InA008784 (P i) :=
    neighbor_admissible (by dsimp [P]; have := hv.1; omega) (poly_edge he' (t+i))
  have hmi (i : ℕ) : P i ∉ Set.range a := hT' (t+i) (by omega)
  by_contra! none
  have choices (i : Fin (F.card+1)) : ∃ c : ↥F, ∃ u : ℕ, c.val*P i.val=u^2+1 := by
    by_contra! no
    exact none i.val (by omega) ⟨had _, hmi _, fun c hc u => no ⟨c,hc⟩ u⟩
  let pick : Fin (F.card+1) → ↥F := fun i => (choices i).choose
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick (by simp)
  have contradict {i j : Fin (F.card+1)} (hlt : i.val < j.val) (h : pick i=pick j) : False := by
    let c := (pick i).val
    have hcF : c ∈ F := (pick i).property
    have hc : c ≤ ∑ n ∈ F, n := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hcF
    have hi : ∃ u, c*P i.val=u^2+1 := (choices i).choose_spec
    have hj : ∃ u, c*P j.val=u^2+1 := by
      change ∃ u, (pick i).val*P j.val=u^2+1
      rw [h]; exact (choices j).choose_spec
    exact isolated_hit (C:=b) hb (by omega : c ≠ b) ⟨le_rfl,by omega⟩ he' hlt
      (by omega : j.val ≤ F.card) hN ⟨hi,hj⟩
  rcases lt_or_gt_of_ne (show i.val≠j.val from fun e => hij (Fin.ext e)) with h|h
  · exact contradict h eq
  · exact contradict h eq.symm

/-- Arithmetic exposure. The admissible numbers that are never legal
neighbors of any term are contained in finitely many square-neighbor families. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ F : Finset ℕ, ∀ y : ℕ,
  InA008784 y → y ∉ Set.range a → (∀ n u : ℕ, a n*y ≠ u^2+1) →
  ∃ c ∈ F, ∃ s : ℕ, c*y=s^2+1

/-- Greedy competition. Every omitted number that was a legal neighbor at
some point was already a legal neighbor of a term in a bounded initial segment. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ N : ℕ, ∀ y : ℕ,
  InA008784 y → y ∉ Set.range a → (∃ n u : ℕ, a n*y=u^2+1) →
  ∃ n ≤ N, ∃ s : ℕ, a n*y=s^2+1

theorem main : H1 → H2 → OMA.R_oeis_a082607_R1.H2 := by
  classical
  intro arithmetic greedy a ha v hv
  by_contra hm
  change v ∉ Set.range a at hm
  obtain ⟨F,hF⟩ := arithmetic a ha
  obtain ⟨N,hN⟩ := greedy a ha
  let G := F ∪ (range (N+1)).image a
  obtain ⟨b,s,_,_,_,T,ht⟩ := escaping_blocks ha hv hm G
  obtain ⟨i,_,hy,hmiss,havoid⟩ := ht T le_rfl
  by_cases h : ∃ n u : ℕ, a n*(b*(T+i)^2+2*s*(T+i)+v)=u^2+1
  · obtain ⟨n,hn,w,hw⟩ := hN _ hy hmiss h
    exact havoid (a n) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp; omega))) ⟨w,hw⟩
  · obtain ⟨c,hc,w,hw⟩ := hF _ hy hmiss (by push Not at h; exact h)
    exact havoid c (Finset.mem_union_left _ hc) ⟨w,hw⟩

end OMA.R_oeis_a082607_R1_H2_R1
