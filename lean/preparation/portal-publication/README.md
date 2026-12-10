# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s three-column one-defect coloring recurrence (OEIS A229529)

## Original statement

    For each positive integer $n$, let $a(n)$ count arrays of $n$ rows and three columns with entries in $\{0,1,2\}$. Read the cells from left to right within each row and from top to bottom across the rows. Each occurrence of a color $c$ must be preceded by an occurrence of every color smaller than $c$.
    
    Use the bonds from $(i,j)$ to $(i,j+1)$ and to $(i+1,j+1)$, together with those from $(i,j+1)$ to $(i+1,j)$, whenever both cells are in the array. Exactly one bond must have equal colors at its two endpoints.
    
    Is the following recurrence valid in $\mathbb{Z}$ for every integer $n\ge 6$?
    $$a(n)=10a(n-1)-29a(n-2)+20a(n-3)-4a(n-4).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229529 (entry dated 25 September 2013), sequence description and first formula.

## Definitions and assumptions

    The sequence starts at $n=1$ as in the OEIS entry. The recurrence starts at $n=6$, so its earliest right-hand index is $2$.
