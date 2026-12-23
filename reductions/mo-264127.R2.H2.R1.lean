import OMAReductions.R_mo_264127_R2
import Mathlib

/-!
For the neighbor-infection question in MathOverflow 264127, this reduction
proves strict short-time dominance with an explicit interval. It eliminates
the infinite graph, continuous time and enumeration of contact words from the
remaining comparisons. In each finite graph an iteration over infected sets
counts the successful words at every length. A rational finite sum, with a
factorial-tail error, then tests either neighborhood configuration. The
condition on the rational truncation length permits a geometric tail estimate.
-/
noncomputable section
namespace GraphPassage
open OMA.S_mo_264127 Set Filter
open scoped Topology
variable {V : Type} {R T : V → V → Prop} {i j : V}

theorem liftZero (w : Fin 0 → V × V) : hit R i j 0 w → hit T i j 0 w := id

theorem liftOne (hij : R i j → T i j) (w : Fin 1 → V × V) :
    hit R i j 1 w → hit T i j 1 w := by
  simp only [hit,Fin.tail]
  grind

theorem liftTwo (hij : R i j → T i j)
    (h2 : ∀ u, R i u → R u j → T i u ∧ T u j) (w : Fin 2 → V × V) :
    hit R i j 2 w → hit T i j 2 w := by
  simp only [hit,Fin.tail]
  grind

theorem liftThree (hij : R i j → T i j)
    (h2 : ∀ u, R i u → R u j → T i u ∧ T u j)
    (h3 : ∀ u v, R i u → R u v → R v j → T i u ∧ T u v ∧ T v j)
    (w : Fin 3 → V × V) : hit R i j 3 w → hit T i j 3 w := by
  simp only [hit,Fin.tail]
  grind

theorem strictTwo {u : V} (ij : i ≠ j) (iu : i ≠ u) (uj : u ≠ j)
    (t1 : T i u) (t2 : T u j) (missing : ¬R u j) :
    ∃ w : Fin 2 → V × V, hit T i j 2 w ∧ ¬hit R i j 2 w := by
  refine ⟨![(i,u),(u,j)],?_⟩
  simp [hit,Fin.tail,ij,iu,uj,t1,t2,missing]

theorem strictThree {u v : V} (ij : i ≠ j) (iu : i ≠ u) (iv : i ≠ v)
    (uj : u ≠ j) (vj : v ≠ j) (uv : u ≠ v)
    (t1 : T i u) (t2 : T u v) (t3 : T v j) (missing : ¬R u v) :
    ∃ w : Fin 3 → V × V, hit T i j 3 w ∧ ¬hit R i j 3 w := by
  refine ⟨![(i,u),(u,v),(v,j)],?_⟩
  simp [hit,Fin.tail,ij,iu,iv,uj,vj,uv,t1,t2,t3,missing]

theorem countLE [Fintype V] {k : ℕ} (h : ∀ w, hit R i j k w → hit T i j k w) :
    successes R i j k ≤ successes T i j k := by
  classical
  apply Finset.card_le_card
  intro w hw; simpa using h w (by simpa using hw)

theorem countLT [Fintype V] {k : ℕ} (h : ∀ w, hit R i j k w → hit T i j k w)
    (extra : ∃ w, hit T i j k w ∧ ¬hit R i j k w) : successes R i j k < successes T i j k := by
  classical
  unfold successes
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro w hw; simpa using h w (by simpa using hw)
  · obtain ⟨w,yes,no⟩ := extra
    intro eq
    have mem : w ∈ Finset.univ.filter (fun v => hit T i j k v) := by simpa
    rw [← eq] at mem
    exact no (by simpa using mem)

end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127 Filter Set
open scoped Topology BigOperators
variable {V : Type} [Fintype V]


theorem measureCount (R : V → V → Prop) (i j : V) (k : ℕ) :
    (successes R i j k:ℝ) ≤ (((Fintype.card V:ℝ)^2))^k := by
  classical
  have B : successes R i j k ≤ (Fintype.card V * Fintype.card V)^k := by
    calc _ ≤ Fintype.card (Fin k → V × V) := Finset.card_le_univ _
         _ = _ := by simp
  rw [pow_two]; exact_mod_cast B


theorem termNN (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ)) := by positivity

theorem termBound (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ)) ≤ (((Fintype.card V:ℝ)^2)*t)^k := by
  rw [mul_pow]
  exact (div_le_self (by positivity) (by exact_mod_cast k.factorial_pos)).trans (mul_le_mul_of_nonneg_right (measureCount R i j k) (pow_nonneg ht k))

theorem summableTerm (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) (small : ((Fintype.card V:ℝ)^2)*t < 1) :
    Summable ((fun k : ℕ => (successes R i j k:ℝ)*t^k/(k.factorial:ℝ))) := by
  have hL : 0 ≤ ((Fintype.card V:ℝ)^2) := by positivity
  exact Summable.of_nonneg_of_le (termNN _ _ _ ht) (termBound _ _ _ ht)
    (summable_geometric_of_lt_one (mul_nonneg hL ht) small)

theorem tailBound (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) (half : ((Fintype.card V:ℝ)^2)*t ≤ 1/2) (m : ℕ) :
    (∑' j' : ℕ, ((successes R i j (j'+m):ℝ)*t^(j'+m)/((j'+m).factorial:ℝ))) ≤ 2*(((Fintype.card V:ℝ)^2)*t)^m := by
  have nonneg : 0 ≤ ((Fintype.card V:ℝ)^2)*t := mul_nonneg (by positivity) ht
  have small : ((Fintype.card V:ℝ)^2)*t < 1 := by linarith
  have sum := summable_geometric_of_lt_one nonneg small
  have sum' : Summable (fun n : ℕ => ((successes R i j (n+m):ℝ)*t^(n+m)/((n+m).factorial:ℝ))) := (summable_nat_add_iff m).mpr (summableTerm R i j ht small)
  calc _ ≤ ∑' n : ℕ, (((Fintype.card V:ℝ)^2)*t)^n*(((Fintype.card V:ℝ)^2)*t)^m := by
              apply Summable.tsum_le_tsum _ sum' (sum.mul_right _)
              intro n; rw [← pow_add]; exact termBound R i j ht _
       _ = (1-((Fintype.card V:ℝ)^2)*t)⁻¹*(((Fintype.card V:ℝ)^2)*t)^m := by rw [tsum_mul_right,tsum_geometric_of_lt_one nonneg small]
       _ ≤ _ := mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)) (pow_nonneg nonneg _)


theorem cutoffPos (m : ℕ) : 0 < (1/(4*(m.factorial:ℝ)*(1+(Fintype.card V:ℝ)^2)^(m+1))) := by positivity

theorem firstGap {R T : V → V → Prop} {i j : V} {m : ℕ}
    (prior : ∀ k < m, successes R i j k ≤ successes T i j k)
    (gap : successes R i j m < successes T i j m)
    {t : ℝ} (ht : 0 < t) (time : t ≤ (1/(4*(m.factorial:ℝ)*(1+(Fintype.card V:ℝ)^2)^(m+1)))) : prob R i j t < prob T i j t := by
  let L := ((Fintype.card V:ℝ)^2)
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have F : 1 ≤ (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have f0 : 0 < (m.factorial:ℝ) := by positivity
  have B : 1 ≤ (1+L)^(m+1) := one_le_pow₀ (by linarith)
  have w : L ≤ (1+L)^(m+1) := by
    rw [pow_succ]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 1+L by linarith) (n := m),mul_nonneg L0 (sub_nonneg.mpr (one_le_pow₀ (show (1:ℝ) ≤ 1+L by linarith) (n := m)))]
  have tB : t*(4*(m.factorial:ℝ)*(1+L)^(m+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp time
  have half : L*t ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left B (show 0 ≤ (m.factorial:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_right w ht.le,mul_le_mul_of_nonneg_right F (mul_nonneg ht.le (le_trans zero_le_one B))]
  have small : ((Fintype.card V:ℝ)^2)*t < 1 := by change L*t < 1; linarith
  have smR := summableTerm R i j ht.le small
  have smT := summableTerm T i j ht.le small
  have earlier : (∑ k ∈ Finset.range m, ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ))) ≤ ∑ k ∈ Finset.range m, ((successes T i j k:ℝ)*t^k/(k.factorial:ℝ)) := by
    apply Finset.sum_le_sum; intro k hk
    gcongr; exact_mod_cast prior k (Finset.mem_range.mp hk)
  have gap' : (successes R i j m:ℝ)+1 ≤ successes T i j m := by exact_mod_cast gap
  have first : ((successes R i j m:ℝ)*t^m/(m.factorial:ℝ))+t^m/(m.factorial:ℝ) ≤ ((successes T i j m:ℝ)*t^m/(m.factorial:ℝ)) := by
    rw [← add_div]; gcongr
    nlinarith [mul_le_mul_of_nonneg_right gap' (pow_nonneg ht.le m)]
  have rem : 2*(L*t)^(m+1) < t^m/(m.factorial:ℝ) := by
    have W := pow_le_pow_left₀ L0 (show L ≤ 1+L by linarith) (m+1)
    have h : 2*L^(m+1)*t*(m.factorial:ℝ) < 1 := by
      nlinarith [mul_le_mul_of_nonneg_right W (mul_nonneg ht.le f0.le)]
    rw [lt_div_iff₀ f0,mul_pow,pow_succ t m]
    nlinarith [mul_lt_mul_of_pos_right h (pow_pos ht m)]
  have tailR := tailBound R i j ht.le half (m+1)
  have tailT : 0 ≤ ∑' k : ℕ, ((successes T i j (k+(m+1)):ℝ)*t^(k+(m+1))/((k+(m+1)).factorial:ℝ)) := tsum_nonneg fun k => termNN _ _ _ ht.le _
  unfold prob
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  change (∑' k : ℕ, ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ))) < ∑' k : ℕ, ((successes T i j k:ℝ)*t^k/(k.factorial:ℝ))
  rw [← smR.sum_add_tsum_nat_add (m+1),← smT.sum_add_tsum_nat_add (m+1),Finset.sum_range_succ,Finset.sum_range_succ]
  linarith

end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127

theorem smallTime {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hd : G.IsRegularOfDegree d) (S : Finset V) (i j : S) (hij : G.Adj i.val j.val)
    (hs : ∀ v, G.Adj i.val v → v ∈ S)
    (hn : ¬∃ C : Finset V, C.card = d ∧ i.val ∈ C ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) :
    ∃ m : ℕ, (m = 2 ∨ m = 3) ∧ ∀ t : ℝ, 0 < t → t ≤ (1/(4*(m.factorial:ℝ)*(1+(Fintype.card S:ℝ)^2)^(m+1))) →
      prob (fun x y : S => G.Adj x.val y.val) i j t <
      prob (clique (fun x y : S => G.Adj x.val y.val) i) i j t := by
  classical
  let R (x y : S) := G.Adj x.val y.val
  let T := clique R i
  have adjNe {x y : S} (e : R x y) : x ≠ y := fun eq => e.ne (congrArg Subtype.val eq)
  have ij : i ≠ j := adjNe hij
  have coreEdge {x y : S} (h : x ≠ y) (hx : x = i ∨ R i x) (hy : y = i ∨ R i y) : T x y := ⟨h,hx,hy⟩
  have one : R i j → T i j := fun h => coreEdge (adjNe h) (Or.inl rfl) (Or.inr h)
  have two : ∀ u, R i u → R u j → T i u ∧ T u j := fun u a b =>
    ⟨coreEdge (adjNe a) (Or.inl rfl) (Or.inr a),coreEdge (adjNe b) (Or.inr a) (Or.inr hij)⟩
  have h0 := countLE (R:=R) (T:=T) (i:=i) (j:=j) liftZero
  have h1 := countLE (liftOne one)
  have w2 := liftTwo one two
  by_cases missing : ∃ u : V, G.Adj i.val u ∧ u ≠ j.val ∧ ¬G.Adj u j.val
  · obtain ⟨u,hu,uj,bad⟩ := missing
    let x : S := ⟨u,hs u hu⟩
    have xu : R i x := hu
    have xj : x ≠ j := fun e => uj (congrArg Subtype.val e)
    have extra := strictTwo (R:=R) ij (adjNe xu) xj
      (coreEdge (adjNe xu) (Or.inl rfl) (Or.inr xu)) (coreEdge xj (Or.inr xu) (Or.inr hij)) bad
    exact ⟨2,Or.inl rfl,fun _ ht hm => firstGap (fun k hk => by interval_cases k <;> assumption) (countLT w2 extra) ht hm⟩
  have adjacentToTarget {u : V} (hu : G.Adj i.val u) (uj : u ≠ j.val) : G.Adj u j.val := by
    by_contra h; exact missing ⟨u,hu,uj,h⟩
  let C := insert i.val ((G.neighborFinset i.val).erase j.val)
  have hi : i.val ∈ C := Finset.mem_insert_self _ _
  have mem {u : V} : u ∈ C ↔ u = i.val ∨ u ≠ j.val ∧ G.Adj i.val u := by simp [C]
  have noI : i.val ∉ (G.neighborFinset i.val).erase j.val := by simp
  have hj : j.val ∈ G.neighborFinset i.val := (G.mem_neighborFinset _ _).mpr hij
  have card : C.card = d := by
    simpa [C,Finset.card_insert_of_notMem noI,G.card_neighborFinset_eq_degree,hd.degree_eq] using
      (Finset.card_erase_add_one hj)
  have sub : C ⊆ G.neighborFinset j.val := by
    intro x hx; apply (G.mem_neighborFinset _ _).mpr
    rcases mem.mp hx with rfl | ⟨xj,hx⟩
    · exact hij.symm
    · exact (adjacentToTarget hx xj).symm
  have eqC : C = G.neighborFinset j.val := Finset.eq_of_subset_of_card_le sub (by rw [card,G.card_neighborFinset_eq_degree,hd.degree_eq])
  have back {v : S} (hv : R v j) : v=i ∨ R i v := by
    have vm : v.val ∈ C := eqC ▸ (G.mem_neighborFinset _ _).mpr hv.symm
    rcases mem.mp vm with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h.2
  have three : ∀ u v, R i u → R u v → R v j → T i u ∧ T u v ∧ T v j := fun u v hu huv hv =>
    ⟨coreEdge (adjNe hu) (Or.inl rfl) (Or.inr hu),
      coreEdge (adjNe huv) (Or.inr hu) (back hv),coreEdge (adjNe hv) (back hv) (Or.inr hij)⟩
  have badPair : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬G.Adj a b := by
    by_contra! h
    exact hn ⟨C,card,hi,h⟩
  obtain ⟨a,ha,b,hb,ab,miss⟩ := badPair
  have ea := mem.mp ha
  have eb := mem.mp hb
  have ai : a ≠ i.val := by
    rintro rfl
    rcases eb with e | e
    · exact ab e.symm
    · exact miss e.2
  have bi : b ≠ i.val := by
    rintro rfl
    rcases ea with e | e
    · exact ab e
    · exact miss e.2.symm
  have A := ea.resolve_left ai
  have B := eb.resolve_left bi
  let x : S := ⟨a,hs a A.2⟩
  let y : S := ⟨b,hs b B.2⟩
  have xa : R i x := A.2
  have ya : R i y := B.2
  have xj : x ≠ j := fun e => A.1 (congrArg Subtype.val e)
  have yj : y ≠ j := fun e => B.1 (congrArg Subtype.val e)
  have xy : x ≠ y := fun e => ab (congrArg Subtype.val e)
  have extra := strictThree (R:=R) ij (adjNe xa) (adjNe ya) xj yj xy
    (coreEdge (adjNe xa) (Or.inl rfl) (Or.inr xa)) (coreEdge xy (Or.inr xa) (Or.inr ya))
    (coreEdge yj (Or.inr ya) (Or.inr hij)) miss
  have h2 := countLE w2
  exact ⟨3,Or.inr rfl,fun _ ht hm => firstGap (fun k hk => by interval_cases k <;> assumption)
    (countLT (liftThree one two three) extra) ht hm⟩

end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127 Filter Set
open scoped Topology BigOperators
variable {V : Type} [Fintype V]

theorem termSharp (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ)) ≤ (((Fintype.card V:ℝ)^2)*t)^k/k.factorial := by
  rw [mul_pow]; gcongr; exact measureCount R i j k

theorem allSummable (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    Summable ((fun k : ℕ => (successes R i j k:ℝ)*t^k/(k.factorial:ℝ))) :=
  Summable.of_nonneg_of_le (termNN _ _ _ ht) (termSharp _ _ _ ht) (Real.summable_pow_div_factorial _)

theorem seriesContinuous (R : V → V → Prop) (i j : V) (b : ℝ) :
    ContinuousOn (fun t => ∑' k : ℕ, ((successes R i j k:ℝ)*t^k/(k.factorial:ℝ))) (Icc 0 b) := by
  apply continuousOn_tsum (u:= fun k : ℕ => (((Fintype.card V:ℝ)^2)*b)^k/k.factorial)
  · intro k; fun_prop
  · exact Real.summable_pow_div_factorial _
  · intro k t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (termNN _ _ _ ht.1 _)]
    apply (termSharp _ _ _ ht.1 _).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by positivity) ht.1) (mul_le_mul_of_nonneg_left ht.2 (by positivity)) k) (by positivity)

theorem rationalTest {R T : V → V → Prop} {i j : V} {q : ℚ} (hq : 0 ≤ q)
    (test : ∀ K : ℕ, 2*(Fintype.card V:ℚ)^2*q ≤ K →
      (∑ k ∈ Finset.range K, (successes R i j k : ℚ)*q^k/k.factorial) ≤
      (∑ k ∈ Finset.range K, (successes T i j k : ℚ)*q^k/k.factorial) +
      2*((Fintype.card V:ℚ)^2*q)^K/K.factorial) :
    (∑' k : ℕ, ((successes R i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ))) ≤ ∑' k : ℕ, ((successes T i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ)) := by
  have pos : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have limR := (allSummable R i j pos).hasSum.tendsto_sum_nat
  have limT := (allSummable T i j pos).hasSum.tendsto_sum_nat
  have err := (Real.summable_pow_div_factorial (((Fintype.card V:ℝ)^2)*(q:ℝ))).tendsto_atTop_zero.const_mul 2
  have lim := limT.add err
  simp only [mul_zero,add_zero] at lim
  apply le_of_tendsto_of_tendsto limR lim
  filter_upwards [eventually_ge_atTop ⌈2*(Fintype.card V:ℚ)^2*q⌉₊] with K hK
  have h := test K ((Nat.le_ceil _).trans (by exact_mod_cast hK))
  change (∑ k ∈ Finset.range K, ((successes R i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ))) ≤ (∑ k ∈ Finset.range K, ((successes T i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ))) + 2*((((Fintype.card V:ℝ)^2)*(q:ℝ))^K/(K.factorial:ℝ))
  push_cast at *
  rw [← mul_div_assoc]
  exact_mod_cast h

theorem allTimeTest {R T : V → V → Prop} {i j : V} {a : ℝ}
    (lower : ∀ t, 0 ≤ t → t ≤ a → prob R i j t ≤ prob T i j t)
    (test : ∀ q : ℚ, 0 ≤ q → a < (q:ℝ) → ∀ K : ℕ, 2*(Fintype.card V:ℚ)^2*q ≤ K →
      (∑ k ∈ Finset.range K, (successes R i j k : ℚ)*q^k/k.factorial) ≤
      (∑ k ∈ Finset.range K, (successes T i j k : ℚ)*q^k/k.factorial) +
      2*((Fintype.card V:ℚ)^2*q)^K/K.factorial)
    (t : ℝ) (ht : 0 ≤ t) : prob R i j t ≤ prob T i j t := by
  by_cases time : t ≤ a
  · exact lower t ht time
  have b : t < t+1 := by linarith
  let f (z : ℝ) := ∑' k : ℕ, ((successes R i j k:ℝ)*z^k/(k.factorial:ℝ))
  let g (z : ℝ) := ∑' k : ℕ, ((successes T i j k:ℝ)*z^k/(k.factorial:ℝ))
  have hf := seriesContinuous R i j (t+1)
  have hg := seriesContinuous T i j (t+1)
  have realTest : f t ≤ g t := by
    by_contra! h
    have mem : t ∈ Icc 0 (t+1) := ⟨ht,b.le⟩
    have H := ((hg t mem).eventually_lt (hf t mem) h)
    rw [eventually_nhdsWithin_iff] at H
    obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp H
    obtain ⟨q,hqt,hqδ⟩ := exists_rat_btwn (show t < min (t+1) (t+δ) by simp [b,hδ])
    have hq : (0:ℝ) ≤ q := ht.trans hqt.le
    have hq' := rationalTest (by exact_mod_cast hq : 0 ≤ q) (test q (by exact_mod_cast hq) ((lt_of_not_ge time).trans hqt))
    have opp := ball (y:=(q:ℝ)) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hqt)]; linarith [lt_min_iff.mp hqδ]) ⟨hq,(lt_min_iff.mp hqδ).1.le⟩
    exact (not_lt_of_ge hq') opp
  exact mul_le_mul_of_nonneg_left realTest (Real.exp_pos _).le

end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127 Filter Set
open scoped Topology BigOperators
variable {V : Type} [Fintype V]

theorem factorialTail {x : ℝ} (hx : 0 ≤ x) (K : ℕ) (hK : 2*x ≤ K) :
    (∑' r : ℕ, x^(r+K)/((r+K).factorial:ℝ)) ≤ 2*x^K/(K.factorial:ℝ) := by
  let c := x^K/(K.factorial:ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have B : ∀ r : ℕ, x^(r+K)/((r+K).factorial:ℝ) ≤ ((1/2:ℝ)^r)*c := by
    intro r
    induction r with
    | zero => simp [c]
    | succ r ih =>
      have hr : 0 < (r+K+1:ℝ) := by positivity
      have frac : x/(r+K+1:ℝ) ≤ 1/2 := (div_le_iff₀ hr).mpr (by push_cast at *; linarith)
      have eqn : (r+1+K)=(r+K)+1 := by omega
      rw [eqn,pow_succ x,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
      calc _ = (x^(r+K)/((r+K).factorial:ℝ))*(x/(r+K+1:ℝ)) := by push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring
           _ ≤ ((1/2:ℝ)^r*c)*(1/2) := mul_le_mul ih frac (by positivity) (by positivity)
           _ = _ := by ring
  have geometr := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1/2:ℝ)<1)
  have s := (summable_nat_add_iff K).mpr (Real.summable_pow_div_factorial x)
  apply (s.tsum_le_tsum B (geometr.mul_right c)).trans_eq
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [c]; ring

end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127 Filter Set
open scoped Topology BigOperators
variable {V : Type} [Fintype V]

/-- At each rational time the stated comparison implies every finite test. -/
theorem testsNecessary {R T : V → V → Prop} {i j : V} {q : ℚ} (hq : 0 ≤ q)
    (comparisonAtQ : prob R i j q ≤ prob T i j q) (K : ℕ) (large : 2*(Fintype.card V:ℚ)^2*q ≤ K) :
    (∑ k ∈ Finset.range K, (successes R i j k : ℚ)*q^k/k.factorial) ≤
    (∑ k ∈ Finset.range K, (successes T i j k : ℚ)*q^k/k.factorial) +
    2*((Fintype.card V:ℚ)^2*q)^K/K.factorial := by
  let L := ((Fintype.card V:ℝ)^2)
  have pos : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have lp : 0 ≤ L*(q:ℝ) := mul_nonneg (by dsimp [L]; positivity) pos
  have hk : 2*(L*(q:ℝ)) ≤ K := by dsimp [L]; rw [← mul_assoc]; exact_mod_cast large
  have sR := allSummable R i j pos
  have sT := allSummable T i j pos
  have pr : (∑ k ∈ Finset.range K, ((successes R i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ))) ≤ ∑' k : ℕ, ((successes R i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ)) :=
    sR.sum_le_tsum _ (fun k _ => termNN _ _ _ pos k)
  have both : (∑' k : ℕ, ((successes R i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ))) ≤ ∑' k : ℕ, ((successes T i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ)) :=
    (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp comparisonAtQ
  rw [← sT.sum_add_tsum_nat_add K] at both
  have tail : (∑' r : ℕ, (fun k : ℕ => (successes T i j k:ℝ)*(q:ℝ)^k/(k.factorial:ℝ)) (r+K)) ≤ 2*(L*(q:ℝ))^K/(K.factorial:ℝ) := by
    refine le_trans ?_ (factorialTail lp K hk)
    apply ((summable_nat_add_iff K).mpr sT).tsum_le_tsum _ ((summable_nat_add_iff K).mpr (Real.summable_pow_div_factorial _))
    exact fun r => termSharp _ _ _ pos _
  have bound := pr.trans (both.trans (add_le_add_right tail _))
  dsimp only [L] at bound
  exact_mod_cast bound
end GraphPassage
end

noncomputable section
namespace GraphPassage
open OMA.S_mo_264127
variable {V : Type} [Fintype V] [DecidableEq V]
theorem wordIteration (R : V → V → Prop) [DecidableRel R] (j : V)
    (u : ℕ → Finset V → ℕ)
    (base : ∀ A, u 0 A = if j ∈ A then 1 else 0)
    (step : ∀ k A, u (k+1) A = ∑ e : V × V,
      u k (if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A))
    (i : V) (k : ℕ) : u k {i} = successes R i j k := by
  classical
  have iter : ∀ k A, u k A = ∑ w : Fin k → V × V, if ∃ v ∈ A, hit R v j k w then 1 else 0 := by
    intro n; induction n with
    | zero => intro A; simpa [hit] using base A
    | succ k ih =>
      intro A
      rw [step]
      let E := Fin.consEquiv (fun _ : Fin (k+1) => V × V)
      rw [← E.sum_comp (fun w : Fin (k+1) → V × V => if ∃ v ∈ A, hit R v j (k+1) w then (1:ℕ) else 0)]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [ih]
      apply Finset.sum_congr rfl
      intro w _
      change (if ∃ v ∈ _, hit R v j k w then (1:ℕ) else 0) =
        (if ∃ v ∈ A, hit R v j (k+1) (Fin.cons e w) then 1 else 0)
      simp only [hit,Fin.cons_zero,Fin.tail_cons]
      have hiff : (∃ v ∈ (if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A), hit R v j k w) ↔
          (∃ v ∈ A, hit R v j k w ∨ v = e.1 ∧ R e.1 e.2 ∧ hit R e.2 j k w) := by
        by_cases good : e.1 ∈ A ∧ R e.1 e.2
        · rw [if_pos good]
          constructor
          · rintro ⟨v,hv,hh⟩
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ⟨e.1,good.1,Or.inr ⟨rfl,good.2,hh⟩⟩
            · exact ⟨v,hv,Or.inl hh⟩
          · rintro ⟨v,hv,hh | ⟨_,_,hh⟩⟩
            · exact ⟨v,Finset.mem_insert_of_mem hv,hh⟩
            · exact ⟨e.2,Finset.mem_insert_self _ _,hh⟩
        · rw [if_neg good]
          constructor
          · rintro ⟨v,hv,hh⟩; exact ⟨v,hv,Or.inl hh⟩
          · rintro ⟨v,hv,hh | ⟨rfl,he,hh⟩⟩
            · exact ⟨v,hv,hh⟩
            · exact False.elim (good ⟨hv,he⟩)
      simp only [hiff]
  rw [iter,successes,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Finset.mem_singleton,exists_eq_left]
end GraphPassage
end

noncomputable section
namespace OMA.R_mo_264127_R2_H2_R1
open OMA.S_mo_264127 GraphPassage
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) (d : ℕ), G.Adj i j → G.degree i = d → (∀ v, G.degree v ≤ d) →
    (¬∃ C : Finset V, C.card = d ∧ i ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) →
    (∃ x, G.Adj i x ∧ x ≠ j ∧ ¬G.Adj x j) → ∀ q : ℚ, 1 < 24*(1+(Fintype.card V:ℚ)^2)^4*q →
    ∀ K : ℕ, 2*(Fintype.card V:ℚ)^2*q ≤ K →
    let edge (b : Bool) (x y : V) := if b then decide (x≠y ∧ (x=i ∨ G.Adj i x) ∧ (y=i ∨ G.Adj i y)) else decide (G.Adj x y)
    let tab (b : Bool) (k : ℕ) := Nat.rec (motive := fun _ => Finset V → ℕ) (fun A : Finset V => if j ∈ A then (1:ℕ) else 0)
      (fun _ prev (A : Finset V) => ∑ e : V × V, prev (if e.1 ∈ A ∧ edge b e.1 e.2 = true then insert e.2 A else A)) k
    let partialSum (b : Bool) := ∑ k ∈ Finset.range K, (tab b k {i}:ℚ)*q^k/k.factorial
    partialSum false ≤ partialSum true + 2*((Fintype.card V:ℚ)^2*q)^K/K.factorial

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) (d : ℕ), G.Adj i j → G.degree i = d → (∀ v, G.degree v ≤ d) →
    (¬∃ C : Finset V, C.card = d ∧ i ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) →
    (∀ x, G.Adj i x → x ≠ j → G.Adj x j) → ∀ q : ℚ, 1 < 24*(1+(Fintype.card V:ℚ)^2)^4*q →
    ∀ K : ℕ, 2*(Fintype.card V:ℚ)^2*q ≤ K →
    let edge (b : Bool) (x y : V) := if b then decide (x≠y ∧ (x=i ∨ G.Adj i x) ∧ (y=i ∨ G.Adj i y)) else decide (G.Adj x y)
    let tab (b : Bool) (k : ℕ) := Nat.rec (motive := fun _ => Finset V → ℕ) (fun A : Finset V => if j ∈ A then (1:ℕ) else 0)
      (fun _ prev (A : Finset V) => ∑ e : V × V, prev (if e.1 ∈ A ∧ edge b e.1 e.2 = true then insert e.2 A else A)) k
    let partialSum (b : Bool) := ∑ k ∈ Finset.range K, (tab b k {i}:ℚ)*q^k/k.factorial
    partialSum false ≤ partialSum true + 2*((Fintype.card V:ℚ)^2*q)^K/K.factorial

theorem main : H1 → H2 → OMA.R_mo_264127_R2.H2 := by
  intro h1 h2 V G _ d hd S i j hij hs hn _ t ht
  classical
  let J := G.induce (↑S : Set V)
  let R (x y : S) := G.Adj x.val y.val
  let T := clique R i
  let emb : S ↪ V := Function.Embedding.subtype _
  have inc (v : S) : (J.neighborFinset v).map emb ⊆ G.neighborFinset v.val := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp hy)
  have sourceDeg : J.degree i = d := by
    have eq : (J.neighborFinset i).map emb = G.neighborFinset i.val := by
      apply Finset.Subset.antisymm (inc i)
      intro y hy
      have hyi := (G.mem_neighborFinset _ _).mp hy
      exact Finset.mem_map.mpr ⟨⟨y,hs y hyi⟩,(J.mem_neighborFinset _ _).mpr hyi,rfl⟩
    simpa [SimpleGraph.card_neighborFinset_eq_degree,hd.degree_eq] using congrArg Finset.card eq
  have maxDeg (v : S) : J.degree v ≤ d := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree,hd.degree_eq] using Finset.card_le_card (inc v)
  have noClique : ¬∃ C : Finset S, C.card = d ∧ i ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → J.Adj x y := by
    rintro ⟨C,hcard,hi,adj⟩
    refine hn ⟨C.map (Function.Embedding.subtype _),by simpa using hcard,Finset.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
    intro x hx y hy ne
    obtain ⟨x,hxC,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hyC,rfl⟩ := Finset.mem_map.mp hy
    exact adj x hxC y hyC (fun eq => ne (congrArg Subtype.val eq))
  let a := (1:ℝ)/(24*(1+(Fintype.card S:ℝ)^2)^4)
  have a0 : 0 < a := by unfold a; positivity
  change prob R i j t ≤ prob T i j t
  apply allTimeTest (a:=a) _ _ t ht
  · intro s hs0 hsa
    rcases eq_or_lt_of_le hs0 with eq | pos
    · subst s
      have z (P : S → S → Prop) : prob P i j 0 = successes P i j 0 := by
        unfold prob
        rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
        simp
      rw [z,z]; rfl
    obtain ⟨m,hm,early⟩ := smallTime G d hd S i j hij hs hn
    apply (early s pos (hsa.trans ?_)).le
    rcases hm with rfl | rfl
    · unfold a
      apply one_div_le_one_div_of_le (by positivity)
      have one : (1:ℝ) ≤ 1+(Fintype.card S:ℝ)^2 := by nlinarith [sq_nonneg (Fintype.card S:ℝ)]
      have p := pow_le_pow_right₀ one (show 3 ≤ 4 by decide)
      exact mul_le_mul (by norm_num) p (by positivity) (by norm_num)
    · unfold a; norm_num
  · intro q _ hq K hK
    have qt : 1 < 24*(1+(Fintype.card S:ℚ)^2)^4*q := by
      have r : 1 < 24*(1+(Fintype.card S:ℝ)^2)^4*(q:ℝ) := by
        rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hq
      exact_mod_cast r
    let edge (b : Bool) (x y : S) := if b then decide (x≠y ∧ (x=i ∨ J.Adj i x) ∧ (y=i ∨ J.Adj i y)) else decide (J.Adj x y)
    let tab (b : Bool) (k : ℕ) := Nat.rec (motive := fun _ => Finset S → ℕ) (fun A : Finset S => if j ∈ A then (1:ℕ) else 0)
      (fun _ prev (A : Finset S) => ∑ e : S × S, prev (if e.1 ∈ A ∧ edge b e.1 e.2 = true then insert e.2 A else A)) k
    let partialSum (b : Bool) := ∑ k ∈ Finset.range K, (tab b k {i}:ℚ)*q^k/k.factorial
    have cert : partialSum false ≤ partialSum true + 2*((Fintype.card S:ℚ)^2*q)^K/K.factorial := by
      by_cases bad : ∃ x : S, J.Adj i x ∧ x≠j ∧ ¬J.Adj x j
      · exact h1 S J i j d hij sourceDeg maxDeg noClique bad q qt K hK
      · exact h2 S J i j d hij sourceDeg maxDeg noClique (fun x hx ne => by by_contra no; exact bad ⟨x,hx,ne,no⟩) q qt K hK
    have value (b : Bool) (n : ℕ) : tab b n {i} = successes (fun x y => edge b x y = true) i j n := by
      apply wordIteration _ _ (tab b) (fun _ => rfl) (fun _ _ => rfl)
    have yes : (fun x y => edge true x y = true) = T := by funext x y; simp [edge,T,clique,J,R]
    have no : (fun x y => edge false x y = true) = R := by funext x y; simp [edge,J,R]
    simpa only [partialSum,value,yes,no] using cert

end OMA.R_mo_264127_R2_H2_R1
end

