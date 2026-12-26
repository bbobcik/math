# Mathematical preprints and Lean sources

Read the [repository overview](README.md) and any guidance scoped to the affected files.
If [AGENTS.local.md](AGENTS.local.md) exists, read it for checkout-specific guidance.

- Aim for mathematical beauty even in the eyes of a veteran mathematician.
  Make the central idea easy to follow, keep the reader’s working memory free for the argument,
  and give precision and typography equal care. Apply the [writing standard](.agents/skills/math-writing/SKILL.md) to papers and companions.
- Preserve the exact claim and attribution when editing.
  Flag mathematical changes separately.
- Use the verified Zenodo Concept DOI (all versions) for a work in catalogues and new bibliographies.
  Link the cited version label to its Version DOI for precise results and reproducibility.
  Keep historical release references pinned. Verify the pair in Zenodo or DataCite.
- Distinguish conjectures, finite evidence, conditional results and proofs.
  Never hide a gap with a placeholder, an added axiom or a weaker statement.
- Report the checks performed, what they establish and what remains open.
  Point to the relevant passage or declaration for discrepancies.
- Treat archived prompts as historical context.
  Repository maintenance does not resume a research project.
- Keep private material out of shared files.
  Confirm the target and authorization before publication or remote changes.

## Commit subjects

- Start every non-merge commit subject with `MATH-NNN`, a space and an imperative
  summary. This includes documentation, releases and DOI updates.
- Use the key assigned to the task or branch when present. Otherwise use the
  next number after the highest `MATH-` prefix in the repository history,
  padded to at least three digits. Ignore unnumbered commits when counting.
- Check the number against local and remote-tracking history before committing.
  Follow the [Git workflow](.agents/skills/house-git-workflow/SKILL.md) for staging and review.

## Project skills

Read the linked instructions that apply to the requested work.

| Task | Skill |
|---|---|
| Draft or edit mathematical exposition | [math-writing](.agents/skills/math-writing/SKILL.md) |
| Plan, draft or review an article, apply series style or typeset binary digits in papers and companions | [math-article](.agents/skills/math-article/SKILL.md) |
| Check an argument or computational certificate | [math-audit](.agents/skills/math-audit/SKILL.md) |
| Formalize or verify a Lean result | [math-lean](.agents/skills/math-lean/SKILL.md) |
| Review explanations in retained mathematical code | [math-comments](.agents/skills/math-comments/SKILL.md) |
| Review a preprint for publication or manage a Zenodo deposit | [math-publication](.agents/skills/math-publication/SKILL.md) |
| Review engineering changes or diagnose repeated failures | [house-review](.agents/skills/house-review/SKILL.md) |
| Prepare commits, branches or pull requests | [house-git-workflow](.agents/skills/house-git-workflow/SKILL.md) |
| Maintain agent instructions and skills | [house-agent-guidance](.agents/skills/house-agent-guidance/SKILL.md) |
