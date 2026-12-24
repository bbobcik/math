---
name: math-publication
description: "Reviews preprints for publication and checks Zenodo metadata when preparing or updating a deposit, including attribution, references and reproducibility."
---

# Review a preprint revision

Identify the intended revision, destination if known and materials the author means to share.
Use the applicable submission requirements when available.
Keep venue-specific uncertainties explicit.
A readiness review grants no permission to upload, tag or release anything.

## Check the reader's copy

- Compare title, author order, affiliations, date and revision across the manuscript and accompanying metadata.
  Flag missing attribution, uncertain reuse permissions or unresolved authorship for the author.
- Match citations to bibliography entries and verify identifiers, versions and cited result numbers against their sources.
  Flag inaccessible references separately from incorrect ones.
- Inspect the final rendering when available.
  Check displays, page breaks, figure labels, fonts, links and unresolved references.
  Identify missing supplements and ensure references to earlier versions still identify the intended revision.

## Zenodo references

- For each new deposit or version, populate **References** explicitly. A bibliography in the PDF alone does not populate this field.
- Enter one plain-text reference per bibliography item in the released PDF's order.
  Check against the matching tagged sources. Preserve attribution, cited versions, locators and link targets.
  Include verified DOI URLs where available and retain both DOI links when the bibliography cites a Zenodo work and a specific version.
- Before publishing, compare the count and contents with the released bibliography.
  After publication, verify the public References section and the ordered entries in `metadata.references` at `https://zenodo.org/api/records/<record-id>`.
  For an authorized metadata correction, edit the existing record and verify that the DOIs, files and unrelated metadata are unchanged.

## Check the evidence

- Match claims of formal verification to exact declarations at this revision.
  Distinguish partial formalization, conditional results and bounded computations.
- Where reproducibility is claimed, check the intended distribution in isolation using its stated dependencies.
  Record missing inputs, local assumptions and any steps that could not be repeated.
- Inspect the actual file list for private notes, credentials, local paths and unrelated generated files.
  Check that every required source, figure and bibliography resource is present.

Report the revision inspected, evidence for each material finding, publication blockers, optional improvements and unchecked items.
Keep a source review distinct from verification of a rendered document or submission package.
