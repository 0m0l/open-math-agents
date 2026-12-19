import OMAStatements.S_mo_234537

-- Term proof: convexity of the LimitTree set by nested LimitTree.rec with Tendsto.const_smul/add_const;
-- converse by rewriting convexHull_eq and recursing on the tree.
theorem OMA.solution : type_of% @OMA.S_mo_234537.main := fun _ => ⟨fun H s => closure_minimal (fun _ => .leaf) (H _ (fun _ hx _ hy a b ha hb hab => hx.rec (fun hz => hy.rec (fun hw => .leaf (convex_convexHull ℝ s hz hw ha hb hab)) fun _ hu ih => .node ih ((hu.const_smul b).const_add _)) fun _ hu ih => .node ih ((hu.const_smul a).add_const _)) fun _ _ => .node), fun H s hc hs => isClosed_of_closure_subset fun x hx => ((hc.convexHull_eq ▸ H s) x hx).rec id fun _ hu ih => hs ih hu⟩
