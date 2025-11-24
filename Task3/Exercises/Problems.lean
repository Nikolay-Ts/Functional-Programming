import Exercises.Given
import Mathlib.Tactic.Linarith
import Init.Core




-- Important note for this homework: the build will fail if you do not replace all
-- uses of `sorry` with something meaningful, since we are actually running your code.
-- This means you will get 0 points even if you solved some things.  If you want to
-- submit partial results, return dummy data from functions you haven't implemented yet.


-- Exercise 1: 1 point
-- Compute the total number of views in the database.
def Database.total_views (db : Database) : Nat := db.views.length

-- Exercise 2: 2 points
-- Find the title of the series with the most episodes.
-- If there are multiple such series, return any.
-- If there are no series, return `none`.
def Database.series_with_most_episodes (db : Database) : Option String :=
    if db.series.isEmpty then none else
    db.series.foldl
      (fun acc series =>
        match acc with
        | none => some series
        | some accS => if series.episodes > accS.episodes then some series else acc
      ) none
    |>.map (fun s => s.title)

-- Exercise 3: 2 points
-- Same as the last exercise, but for the series with the most views.
def Database.series_with_most_views (db : Database) : Option String :=
  if db.series.isEmpty || db.views.isEmpty then none else
  let most_view :=
    db.series.foldl
    (fun (most_view_acc: Option (Series × Nat)) s =>
        let c := (db.views.filter (fun v => v.series_id = s.series_id)).length
        match most_view_acc with
        | none => some (s, c)
        | some (_, most_view_accC) =>
            if c > most_view_accC then some (s, c) else most_view_acc
    ) none
  most_view.map (fun (s, _) => s.title)


def billing_to_nat_range (bp: BillingPeriod) : List Nat :=
  match bp with
  | n => List.range ((n+1) * 10) |>.drop (n * 10)


-- Exercise 4: 3 points
-- Find the number of views that fall in the last billing period.
-- Billing periods are numbered by natural numbers and run for ten days each,
-- so billing period 0 is days [0, 9], billing period 1 is days [10, 19], etc.
def Database.views_in_bp (db : Database) (bp : BillingPeriod) : Nat :=
  if db.views.isEmpty then 0 else
  let bp_range := billing_to_nat_range bp
  (db.views.filter (fun v => v.day ∈ bp_range)).length

#eval (funflix_db.views_in_bp 0)



-- create my own version to avoid potential import errors
def insertBy (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

-- Exercise 5: 2 points
-- Compute the per-user bill for the billing period.
-- Return a list of username, bill pairs, sorted by ascending user_id.
-- There is a function `Billing.get_price` that will help you here.
def Database.compute_bill_for_bp (db : Database) (bp : BillingPeriod) : List (String × Nat) :=
  if db.users.isEmpty then [] else
  let billing_range := (List.range ((bp + 1) * 10)).drop (bp * 10)
  sortBy (fun a b => a.fst < b.fst) db.users.toList
    |>.map (fun (uid, user) =>
      let user_views := db.views.filter (fun v => v.user_id = uid ∧ v.day ∈ billing_range)
      (user.name, user.billing.get_price user_views.length)
    )

#eval funflix_db.compute_bill_for_bp 4
