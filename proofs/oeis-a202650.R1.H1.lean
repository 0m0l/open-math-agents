import OMAReductions.R_oeis_a202650_R1

namespace OMA.A202650Finite

private def partitions : ℕ → ℕ → ℕ → List (Multiset ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [0]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, k + 1 =>
    if k ≤ n then
      (partitions f (n - k) (k + 1)).map (fun m => (k + 1) ::ₘ m) ++
        partitions f (n + 1) k
    else partitions f (n + 1) k

private def HasParts (n k : ℕ) (m : Multiset ℕ) : Prop :=
  m.sum = n ∧ ∀ x ∈ m, 0 < x ∧ x ≤ k

private theorem mem_partitions {f n k : ℕ} (hf : n + k < f) (m : Multiset ℕ) :
    m ∈ partitions f n k ↔ HasParts n k m := by
  induction f generalizing n k m with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero =>
      simp only [partitions, List.mem_singleton]
      constructor
      · rintro rfl
        simp [HasParts]
      · intro ⟨hs, hp⟩
        apply Multiset.eq_zero_of_forall_notMem
        intro x hx
        have h := Multiset.le_sum_of_mem hx
        have := (hp x hx).1
        omega
    | succ n =>
      cases k with
      | zero =>
        simp only [partitions, List.not_mem_nil, false_iff]
        intro ⟨hs, hp⟩
        have hm : m = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
          have := hp x hx
          omega
        simp [hm] at hs
      | succ k =>
        have hskip : n + 1 + k < f := by omega
        rw [partitions]
        split
        · rename_i hkn
          have htake : n - k + (k + 1) < f := by omega
          simp only [List.mem_append, List.mem_map, ih hskip, ih htake]
          constructor
          · rintro (⟨a, ⟨hs, hp⟩, rfl⟩ | ⟨hs, hp⟩)
            · refine ⟨by rw [Multiset.sum_cons, hs]; omega, ?_⟩
              intro x hx
              rcases Multiset.mem_cons.mp hx with rfl | hx
              · omega
              · exact hp x hx
            · exact ⟨hs, fun x hx => ⟨(hp x hx).1, (hp x hx).2.step⟩⟩
          · intro ⟨hs, hp⟩
            by_cases hmem : k + 1 ∈ m
            · left
              have he := Multiset.cons_erase hmem
              refine ⟨m.erase (k + 1), ⟨?_, ?_⟩, he⟩
              · have hsum := congrArg Multiset.sum he
                rw [Multiset.sum_cons, hs] at hsum
                omega
              · intro x hx
                exact hp x (he ▸ Multiset.mem_cons_of_mem hx)
            · right
              refine ⟨hs, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
              have := (hp x hx).2
              by_contra ht
              have he : x = k + 1 := by omega
              exact hmem (he ▸ hx)
        · rename_i hkn
          rw [ih hskip]
          constructor
          · exact fun ⟨hs, hp⟩ => ⟨hs, fun x hx => ⟨(hp x hx).1, (hp x hx).2.step⟩⟩
          · intro ⟨hs, hp⟩
            refine ⟨hs, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
            have := Multiset.le_sum_of_mem hx
            omega

private theorem partitions_nodup {f n k : ℕ} (hf : n + k < f) :
    (partitions f n k).Nodup := by
  induction f generalizing n k with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp [partitions]
    | succ n =>
      cases k with
      | zero => simp [partitions]
      | succ k =>
        have hskip : n + 1 + k < f := by omega
        rw [partitions]
        split
        · rename_i hkn
          have htake : n - k + (k + 1) < f := by omega
          rw [List.nodup_append']
          refine ⟨(ih htake).map (fun _ _ h => (Multiset.cons_inj_right _).mp h), ih hskip, ?_⟩
          intro m hm hm'
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
          have h := (mem_partitions hskip _).mp hm'
          have := (h.2 (k + 1) (Multiset.mem_cons_self _ _)).2
          omega
        · exact ih hskip

private def partCount (n : ℕ) : ℕ := (partitions (2*n+1) n n).length

private theorem partition_card (n : ℕ) : Fintype.card (Nat.Partition n) = partCount n := by
  let choices : Finset (Multiset ℕ) :=
    ⟨↑(partitions (2*n+1) n n), partitions_nodup (by omega)⟩
  have hm (m : Multiset ℕ) : m ∈ choices ↔ HasParts n n m := by
    exact mem_partitions (by omega) m
  let e : Nat.Partition n ≃ ↥choices :=
    { toFun := fun p => ⟨p.parts, (hm _).mpr ⟨p.parts_sum,
          fun _ hx => ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩⟩⟩
      invFun := fun m => ⟨m.val, fun hx => ((hm _).mp m.property).2 _ hx |>.1,
          ((hm _).mp m.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl


open OMA.S_oeis_a202650

/-- Distinguish partitions by their sole part greater than one. -/
private theorem partition_bound (m : ℕ) : m - 1 ≤ p m := by
  let f (i : Fin (m - 1)) : Nat.Partition m :=
    ⟨(i.val + 2) ::ₘ Multiset.replicate (m - (i.val + 2)) 1,
      by
        intro j hj
        rcases Multiset.mem_cons.mp hj with rfl | hj
        · omega
        · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hj
          decide,
      by
        rw [Multiset.sum_cons, Multiset.sum_replicate]
        simp only [smul_eq_mul, mul_one]
        have := i.isLt
        omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hm : i.val + 2 ∈ (f i).parts := by
      change i.val + 2 ∈ (i.val + 2) ::ₘ Multiset.replicate (m - (i.val + 2)) 1
      exact Multiset.mem_cons_self _ _
    rw [h] at hm
    change i.val + 2 ∈ (j.val + 2) ::ₘ Multiset.replicate (m - (j.val + 2)) 1 at hm
    rcases Multiset.mem_cons.mp hm with hm | hm
    · omega
    · obtain ⟨_, he⟩ := Multiset.mem_replicate.mp hm
      omega
  simpa only [Fintype.card_fin, p] using Fintype.card_le_of_injective f hf

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic (n + 1)).prod
    (Set.finite_Iic (n + 1)))).subset ?_
  rintro ⟨r,k,m⟩ (⟨_, _, hkm, hs⟩ : P n r k m)
  have h := partition_bound m
  change r ≤ n ∧ k ≤ n + 1 ∧ m ≤ n + 1
  omega

private def small (x : ℕ) : ℕ := [1,1,2,3,5,7,11,15,22,30,42].getD x 0

private theorem p_eq_small {x : ℕ} (hx : x < 11) : p x = small x := by
  rw [p, partition_card]
  exact (by decide : ∀ i : Fin 11, partCount i.val = small i.val) ⟨x, hx⟩

private def dataK (data i : ℕ) : ℕ := (data >>> (8 * i)) % 16
private def dataM (data i : ℕ) : ℕ := (data >>> (8 * i + 4)) % 16

private def ValidSmall (n k m : ℕ) : Prop :=
  0 < k ∧ k ≤ m ∧ m < 11 ∧ small k + small m ≤ n ∧
    let r := n - (small k + small m)
    2 ≤ r ∧ r.minFac = r

private instance (n k m : ℕ) : Decidable (ValidSmall n k m) := by
  unfold ValidSmall
  infer_instance

private theorem block {first width data : ℕ}
    (h : ∀ i : Fin width, ValidSmall (first + i.val) (dataK data i.val) (dataM data i.val))
    (n : ℕ) (hl : first ≤ n) (hu : n < first + width) : 0 < a n := by
  let i : Fin width := ⟨n - first, by omega⟩
  obtain ⟨hk, hkm, hm, hs, hp⟩ := h i
  have he : first + i.val = n := by dsimp [i]; omega
  rw [he] at hs hp
  refine (Set.ncard_pos (finite_representations n)).2
    ⟨⟨n - (small (dataK data i.val) + small (dataM data i.val)),
      dataK data i.val, dataM data i.val⟩, Nat.prime_def_minFac.mpr hp, hk, hkm, ?_⟩
  rw [p_eq_small (lt_of_le_of_lt hkm hm), p_eq_small hm]
  omega

/- The low nibble gives the first partition index, and the high nibble the second. -/

private theorem block0 (n : ℕ) (hl : 4 ≤ n) (hu : n < 132) : 0 < a n :=
  block (first := 4) (width := 128)
    (data := 0x2221118355625472445243423332222111322221112111322221112111322221115243423332222111423332222111322221114233322221112111322221114233322221112111423332222111423332222111322221112111322221114233322221112111423332222111322221112111322221112111322221112111211111) (by decide +kernel) n hl hu

private theorem block1 (n : ℕ) (hl : 132 ≤ n) (hu : n < 260) : 0 < a n :=
  block (first := 132) (width := 128)
    (data := 0x1142333222211162445243423332222111211142333222211132222111211132222111625481445243423332222111625462445243423332222111211132222111211162445243423332222111211142333222211142333222211132222111423332222111423332222111211162445243423332222111211142333222211132) (by decide +kernel) n hl hu

private theorem block2 (n : ℕ) (hl : 260 ≤ n) (hu : n < 388) : 0 < a n :=
  block (first := 260) (width := 128)
    (data := 0x2221113222211142333222211142333222211152434233322221114233322221113222211121117244524342333222211142333222211183556254724452434233322221113222211121113222211183556254814452434233322221116244524342333222211121113222211142333222211121114233322221114233322221) (by decide +kernel) n hl hu

private theorem block3 (n : ℕ) (hl : 388 ≤ n) (hu : n < 516) : 0 < a n :=
  block (first := 388) (width := 128)
    (data := 0x3332222111423332222111322221115243423332222111322221115243423332222111625472445243423332222111322221112111322221115243423332222111423332222111322221114233322221112111624452434233322221112111814452434233322221115243423332222111322221115243423332222111423332) (by decide +kernel) n hl hu

private theorem block4 (n : ℕ) (hl : 516 ≤ n) (hu : n < 644) : 0 < a n :=
  block (first := 516) (width := 128)
    (data := 0x1181445243423332222111625462445243423332222111211132222111423332222111423332222111211142333222211142333222211172445243423332222111423332222111211142333222211142333222211172445243423332222111423332222111866572647255625462445243423332222111211162547244524342) (by decide +kernel) n hl hu

private theorem block5 (n : ℕ) (hl : 644 ≤ n) (hu : n < 772) : 0 < a n :=
  block (first := 644) (width := 128)
    (data := 0x1152434233322221113222211142333222211152434233322221113222211142333222211142333222211152434233322221118544524342333222211152434233322221118344524342333222211152434233322221114233322221113222211162546244524342333222211121114233322221114233322221113222211121) (by decide +kernel) n hl hu

private theorem block6 (n : ℕ) (hl : 772 ≤ n) (hu : n < 900) : 0 < a n :=
  block (first := 772) (width := 128)
    (data := 0x5472445243423332222111322221112111322221118355625472445243423332222111322221112111322221118355625481445243423332222111624452434233322221112111322221112111624452434233322221112111625494445243423332222111834452434233322221118455625481445243423332222111322221) (by decide +kernel) n hl hu

private theorem block7 (n : ℕ) (hl : 900 ≤ n) (hu : n < 1028) : 0 < a n :=
  block (first := 900) (width := 128)
    (data := 0x3332222111211142333222211132222111625472445243423332222111423332222111524342333222211142333222211142333222211132222111845562547244524342333222211142333222211142333222211132222111524342333222211181445243423332222111524342333222211132222111837481657264835562) (by decide +kernel) n hl hu

private theorem block8 (n : ℕ) (hl : 1028 ≤ n) (hu : n < 1156) : 0 < a n :=
  block (first := 1028) (width := 128)
    (data := 0x1121118166847483657264845562547244524342333222211142333222211142333222211152434233322221114233322221114233322221113222211121113222211183657264815562547244524342333222211142333222211121116244524342333222211121117244524342333222211142333222211121116244524342) (by decide +kernel) n hl hu

private theorem block9 (n : ℕ) (hl : 1156 ≤ n) (hu : n < 1284) : 0 < a n :=
  block (first := 1156) (width := 128)
    (data := 0x2221112111856572648355625486445243423332222111814452434233322221116254724452434233322221114233322221112111423332222111423332222111322221116254834452434233322221115243423332222111423332222111423332222111854452434233322221115243423332222111624452434233322221) (by decide +kernel) n hl hu

private theorem block10 (n : ℕ) (hl : 1284 ≤ n) (hu : n < 1412) : 0 < a n :=
  block (first := 1284) (width := 128)
    (data := 0x1185445243423332222111846572648155625483445243423332222111524342333222211142333222211142333222211194998692877785988476837781668474836572648155625472445243423332222111423332222111211162547244524342333222211132222111211132222111423332222111211142333222211132) (by decide +kernel) n hl hu

private theorem block11 (n : ℕ) (hl : 1412 ≤ n) (hu : n < 1540) : 0 < a n :=
  block (first := 1412) (width := 128)
    (data := 0x4342333222211152434233322221116254814452434233322221116254724452434233322221114233322221113222211121113222211121118144524342333222211162547244524342333222211142333222211121113222211152434233322221114233322221113222211121113222211183556254a44452434233322221) (by decide +kernel) n hl hu

private theorem block12 (n : ℕ) (hl : 1540 ≤ n) (hu : n < 1668) : 0 < a n :=
  block (first := 1540) (width := 128)
    (data := 0x2221114233322221118774856572648355625484445243423332222111724452434233322221114233322221112111423332222111322221112111423332222111322221118455625481445243423332222111322221115243423332222111322221115243423332222111423332222111322221114233322221116254914452) (by decide +kernel) n hl hu

private theorem block13 (n : ℕ) (hl : 1668 ≤ n) (hu : n < 1796) : 0 < a n :=
  block (first := 1668) (width := 128)
    (data := 0x3332222111211132222111423332222111836572648455625472445243423332222111423332222111423332222111423332222111524342333222211162445243423332222111211162548144524342333222211162445243423332222111211132222111837681668166836572647255625462445243423332222111211132) (by decide +kernel) n hl hu

private theorem block14 (n : ℕ) (hl : 1796 ≤ n) (hu : n < 1924) : 0 < a n :=
  block (first := 1796) (width := 128)
    (data := 0x4452434233322221114233322221114233322221116254814452434233322221116244524342333222211121113222211121113222211142333222211191556254844452434233322221117264815562549144524342333222211152434233322221116254864452434233322221118144524342333222211162546244524342) (by decide +kernel) n hl hu

private theorem block15 (n : ℕ) (hl : 1924 ≤ n) (hu : n < 2052) : 0 < a n :=
  block (first := 1924) (width := 128)
    (data := 0x5481445243423332222111624452434233322221112111724452434233322221114233322221115243423332222111322221112111322221114233322221115243423332222111423332222111816681668765726472556254624452434233322221112111726472556254624452434233322221112111836572648455625472) (by decide +kernel) n hl hu

private theorem block16 (n : ℕ) (hl : 2052 ≤ n) (hu : n < 2180) : 0 < a n :=
  block (first := 2052) (width := 128)
    (data := 0x6572648155625485445243423332222111524342333222211162445243423332222111211132222111423332222111211172647255625462445243423332222111211162548144524342333222211162445243423332222111211132222111211162547244524342333222211142333222211183445243423332222111835562) (by decide +kernel) n hl hu

private theorem block17 (n : ℕ) (hl : 2180 ≤ n) (hu : n < 2308) : 0 < a n :=
  block (first := 2180) (width := 128)
    (data := 0x4452434233322221113222211142333222211142333222211152434233322221113222211121117264815562548144524342333222211152434233322221113222211121117264815562548344524342333222211152434233322221114233322221113222211183828166a47487657264865562548544524342333222211184) (by decide +kernel) n hl hu

private theorem block18 (n : ℕ) (hl : 2308 ≤ n) (hu : n < 2436) : 0 < a n :=
  block (first := 2308) (width := 128)
    (data := 0x5472445243423332222111423332222111423332222111625472445243423332222111423332222111322221114233322221112111322221114233322221118355625472445243423332222111423332222111322221114233322221112111423332222111816681668665726472556254624452434233322221112111625484) (by decide +kernel) n hl hu

private theorem block19 (n : ℕ) (hl : 2436 ≤ n) (hu : n < 2564) : 0 < a n :=
  block (first := 2436) (width := 128)
    (data := 0x3332222111423332222111211142333222211132222111524342333222211185445243423332222111976572649655625487445243423332222111847683828166837481657264835562548544524342333222211132222111423332222111524342333222211162547244524342333222211142333222211132222111845562) (by decide +kernel) n hl hu

private theorem block20 (n : ℕ) (hl : 2564 ≤ n) (hu : n < 2692) : 0 < a n :=
  block (first := 2564) (width := 128)
    (data := 0x1121113222211142333222211142333222211152434233322221113222211121118344524342333222211184556254814452434233322221116254814452434233322221113222211152434233322221117264725562546244524342333222211121116254864452434233322221118166847483657264815562547244524342) (by decide +kernel) n hl hu

private theorem block21 (n : ℕ) (hl : 2692 ≤ n) (hu : n < 2820) : 0 < a n :=
  block (first := 2692) (width := 128)
    (data := 0x6472556254624452434233322221112111322221114233322221112111625494445243423332222111834452434233322221118455625481445243423332222111322221115243423332222111624452434233322221112111724452434233322221114233322221112111322221115243423332222111423332222111322221) (by decide +kernel) n hl hu

private theorem block22 (n : ℕ) (hl : 2820 ≤ n) (hu : n < 2948) : 0 < a n :=
  block (first := 2820) (width := 128)
    (data := 0x4342333222211162548544524342333222211183445243423332222111524342333222211142333222211142333222211187445243423332222111524342333222211181657264835562548544524342333222211132222111423332222111524342333222211142333222211132222111865562548444524342333222211172) (by decide +kernel) n hl hu

private theorem block23 (n : ℕ) (hl : 2948 ≤ n) (hu : n < 3001) : 0 < a n :=
  block (first := 2948) (width := 53)
    (data := 0x8577847683768166816684657264725562546244524342333222211121114233322221114233322221113222211184556254814452) (by decide +kernel) n hl hu

theorem checked (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 3000) : 0 < a n := by
  by_cases h0 : n < 132
  · exact block0 n (by omega) h0
  by_cases h1 : n < 260
  · exact block1 n (by omega) h1
  by_cases h2 : n < 388
  · exact block2 n (by omega) h2
  by_cases h3 : n < 516
  · exact block3 n (by omega) h3
  by_cases h4 : n < 644
  · exact block4 n (by omega) h4
  by_cases h5 : n < 772
  · exact block5 n (by omega) h5
  by_cases h6 : n < 900
  · exact block6 n (by omega) h6
  by_cases h7 : n < 1028
  · exact block7 n (by omega) h7
  by_cases h8 : n < 1156
  · exact block8 n (by omega) h8
  by_cases h9 : n < 1284
  · exact block9 n (by omega) h9
  by_cases h10 : n < 1412
  · exact block10 n (by omega) h10
  by_cases h11 : n < 1540
  · exact block11 n (by omega) h11
  by_cases h12 : n < 1668
  · exact block12 n (by omega) h12
  by_cases h13 : n < 1796
  · exact block13 n (by omega) h13
  by_cases h14 : n < 1924
  · exact block14 n (by omega) h14
  by_cases h15 : n < 2052
  · exact block15 n (by omega) h15
  by_cases h16 : n < 2180
  · exact block16 n (by omega) h16
  by_cases h17 : n < 2308
  · exact block17 n (by omega) h17
  by_cases h18 : n < 2436
  · exact block18 n (by omega) h18
  by_cases h19 : n < 2564
  · exact block19 n (by omega) h19
  by_cases h20 : n < 2692
  · exact block20 n (by omega) h20
  by_cases h21 : n < 2820
  · exact block21 n (by omega) h21
  by_cases h22 : n < 2948
  · exact block22 n (by omega) h22
  exact block23 n (by omega) (by omega)

end OMA.A202650Finite

theorem OMA.solution : OMA.R_oeis_a202650_R1.H1 := by
  intro n hlo hhi
  exact OMA.A202650Finite.checked n (by omega) hhi
