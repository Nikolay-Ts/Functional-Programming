import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Lemma
import Std.Data.HashMap
import Exercises.Given

-- An idea that may be useful:
--   Γ ⊢ C[·] : tyIn, tyOut iff whenever Γ ⊢ e : tyIn we have Γ ⊢ C[·] : tyOut
--
-- Note that these types are not used anywhere in the exercises themselves.
-- However, pick the right definitions here (analogous to how TyJdg is defined
-- for other types) and you will have a much better time stating your lemmas.
inductive ExCtx1.TyJdg : TyCtx → ExCtx1 → Ty → Ty → Prop where
inductive ExCtx.TyJdg : TyCtx → ExCtx → Ty → Ty → Prop where

-- Don't forget you can look at what `IsValueOrHasDecompositionOfExp` is using `#print`:
#print IsValueOrHasDecompositionOfExp

-- Exercise 1 (3 points)
lemma ex_is_value_or_has_decomposition_of_exp : IsValueOrHasDecompositionOfExp := by
  apply Exp.simple_rec
  · intro v
    left
    exact IsValue.value
  · intro n
    right
    refine HasDecomposition.decomposition [] rfl ?_
    exact IsRedex.const
  · intro x
    right
    refine HasDecomposition.decomposition [] rfl ?_
    exact IsRedex.var
  · intro op lhs rhs lIH rIH
    rcases lIH with h_val_l | ⟨ctx_l, eq_l, redex_l⟩
    · cases h_val_l
      rename_i v_l
      rcases rIH with h_val_r | ⟨ctx_r, eq_r, redex_r⟩
      · right
        cases h_val_r
        refine HasDecomposition.decomposition [] rfl ?_
        exact IsRedex.bin_op
      · right
        refine HasDecomposition.decomposition (ExCtx1.binOpRight op v_l :: ctx_r) ?_ redex_r
        rw [eq_r]
        rfl
    · right
      refine HasDecomposition.decomposition (ExCtx1.binOpLeft op rhs :: ctx_l) ?_ redex_l
      rw [eq_l]
      rfl
  · intro x body _
    right
    refine HasDecomposition.decomposition [] rfl ?_
    exact IsRedex.abs

-- Exercise 2 (1 point)
lemma ex_bin_op_progress : BinOpProgress := by
  intro op tyLhs tyRhs tyOut lhs rhs op_ty lhs_ty rhs_ty
  cases op_ty with
  | add_ty =>
    cases lhs_ty with
    | nat_ty =>
      cases rhs_ty with
      | nat_ty =>
        rename_i rn ln
        exists .value (.nat (rn + ln))
        exact BinOpStep.add_step
  | mul_ty =>
    cases lhs_ty with
    | nat_ty =>
      cases rhs_ty with
      | nat_ty =>
        rename_i rn ln
        exists .value (.nat (rn * ln))
        exact BinOpStep.mul_step
  | app_ty =>
    cases lhs_ty with
    | closure_ty =>
      rename_i arg body H
      exists body.subst arg rhs
      exact BinOpStep.app_step rfl

-- Exercise 3 (2 points)
lemma ex_redex_progress : BinOpProgress → RedexProgress := by
  intro bin_op_progress e ty jdg redex
  cases redex
  · rename_i n
    exists .value (.nat n)
    exact HeadStep.const_step
  · cases jdg
    rename_i h_lookup
    simp at h_lookup
  · cases jdg with
    | bin_op_ty h_op h_lhs h_rhs =>
      cases h_lhs with | value_ty h_val_lhs =>
        cases h_rhs with | value_ty h_val_rhs =>
          have ⟨e', step⟩ := bin_op_progress h_op h_val_lhs h_val_rhs
          exists e'
          exact HeadStep.bin_op_step step
  · rename_i x body
    exists .value (.closure x body)
    exact HeadStep.abs_step

-- Exercise 4 (3 points)
theorem ex_progress : IsValueOrHasDecompositionOfExp → RedexProgress → Progress := by
  intro is_value_or_has_decomposition_of_exp redex_progress
  intro e ty jdg
  cases is_value_or_has_decomposition_of_exp e with
  | inl h_val =>
    left
    exact h_val
  | inr h_decomp =>
    right
    cases h_decomp with | decomposition ctx eq h_redex =>
    rename_i e_inner
    have ⟨ty_inner, h_inner_ty⟩ : ∃ ty', Exp.TyJdg ∅ e_inner ty' := by
      rw [eq] at jdg
      clear eq h_redex e
      induction ctx generalizing ty with
      | nil =>
        simp [ExCtx.fill] at jdg
        exists ty
      | cons head tail ih =>
        simp only [ExCtx.fill] at jdg
        cases head
        · cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
            exact ih h_lhs
        · cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
            exact ih h_rhs
    have ⟨e_next, h_head_step⟩ := redex_progress h_inner_ty h_redex
    exists (ExCtx.fill e_next ctx)
    apply Step.ctx_step ctx eq rfl h_head_step

-- Exercise 5 (4 points)
lemma ex_subst_preservation : SubstPreservation := by
  intro v ty e ty' Γ x v_jdg
  revert ty' Γ e
  apply Exp.simple_rec
  · intro v' ty' Γ jdg
    simp [Exp.subst]
    cases jdg with | value_ty h_v =>
      apply Exp.TyJdg.value_ty
      exact h_v
  · intro n ty' Γ jdg
    simp [Exp.subst]
    cases jdg
    apply Exp.TyJdg.const_ty
  · intro y ty' Γ jdg
    cases jdg with | var_ty h_lookup =>
      simp [Exp.subst]
      split
      ·
        next h_eq =>
          subst h_eq
          simp at h_lookup
          try injection h_lookup with h_lookup
          subst h_lookup
          apply Exp.TyJdg.value_ty
          exact v_jdg
      ·
        next h_ne =>
          apply Exp.TyJdg.var_ty
          rw [Std.HashMap.getElem?_insert] at h_lookup
          simp [Ne.symm h_ne] at h_lookup

          exact h_lookup
  · intro op lhs rhs lhs_ih rhs_ih ty' Γ jdg
    cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
      simp [Exp.subst]
      apply Exp.TyJdg.bin_op_ty h_op
      · apply lhs_ih; exact h_lhs
      · apply rhs_ih; exact h_rhs
  · intro y body ih ty' Γ jdg
    cases jdg
    rename_i T_ret T_arg h_body
    simp [Exp.subst]
    split
    ·
      next h_eq =>
        subst h_eq
        apply Exp.TyJdg.abs_ty
        have h_ctx : (Γ.insert y ty).insert y T_arg = Γ.insert y T_arg := by
          apply map_ext; intro k
          simp [Std.HashMap.getElem?_insert]
          split <;> rfl

        rw [←h_ctx]
        exact h_body
    ·
      next h_ne =>
        apply Exp.TyJdg.abs_ty
        apply ih
        have h_ctx : (Γ.insert x ty).insert y T_arg = (Γ.insert y T_arg).insert x ty := by
          apply map_ext; intro k
          simp [Std.HashMap.getElem?_insert]
          by_cases hy : k = y
          · subst hy
            simp [Ne.symm h_ne]
          · by_cases hx : k = x
            · subst hx
              simp [h_ne]
            ·
              rw [if_neg (Ne.symm hy), if_neg (Ne.symm hx)]
              rw [if_neg (Ne.symm hx), if_neg (Ne.symm hy)]
        rw [h_ctx] at h_body
        exact h_body

-- Exercise 6 (2 points)
lemma ex_bin_op_preservation : SubstPreservation → BinOpPreservation := by
  intros subst_preservation op lhsTy rhsTy outTy lhs rhs e'
  intros op_ty lhs_ty rhs_ty step
  cases step with
  | add_step =>
    cases op_ty
    apply Exp.TyJdg.value_ty
    exact Value.TyJdg.nat_ty
  | mul_step =>
    cases op_ty
    apply Exp.TyJdg.value_ty
    exact Value.TyJdg.nat_ty
  | app_step h_eq =>
    subst h_eq
    cases op_ty
    cases lhs_ty
    rename_i h_body
    apply subst_preservation
    · exact rhs_ty
    · exact h_body

-- Exercise 7 (1 point)
lemma ex_head_preservation : BinOpPreservation → HeadPreservation := by
  intro bin_op_preservation e e' ty
  intro jdg head_step
  cases head_step
  case const_step n =>
    cases jdg
    apply Exp.TyJdg.value_ty
    exact Value.TyJdg.nat_ty
  case bin_op_step op lv rv step_proof =>
    cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
      cases h_lhs with | value_ty h_v_lhs =>
      cases h_rhs with | value_ty h_v_rhs =>
        apply bin_op_preservation h_op h_v_lhs h_v_rhs step_proof
  case abs_step x body =>
    cases jdg with | abs_ty h_body =>
      apply Exp.TyJdg.value_ty
      apply Value.TyJdg.closure_ty
      exact h_body

-- Exercise 8 (2 points)
theorem ex_preservation : HeadPreservation → Preservation := by
  intro head_preservation e e' ty
  intro jdg step
  cases step with
  | ctx_step ctx eq1 eq2 h_step =>
    subst eq1
    subst eq2
    revert jdg
    induction ctx generalizing ty with
    | nil =>
      intro jdg
      simp [ExCtx.fill] at *
      apply head_preservation jdg h_step
    | cons head tail ih =>
      intro jdg
      simp [ExCtx.fill] at *
      cases head
      · cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
        apply Exp.TyJdg.bin_op_ty h_op
        · apply ih; exact h_lhs
        · exact h_rhs

      · cases jdg with | bin_op_ty h_op h_lhs h_rhs =>
        apply Exp.TyJdg.bin_op_ty h_op
        · exact h_lhs
        · apply ih; exact h_rhs
